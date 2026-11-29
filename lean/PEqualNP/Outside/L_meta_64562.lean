import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_64562 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293986 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 7]⟩,
      ⟨.or, [5, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 9]⟩,
      ⟨.and, [0, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 12]⟩,
      ⟨.and, [3, 13]⟩, ⟨.and, [4, 14]⟩,
      ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · dsimp only [C]
    decide
  · dsimp only [C]
    decide
  · dsimp only [C]
    decide
