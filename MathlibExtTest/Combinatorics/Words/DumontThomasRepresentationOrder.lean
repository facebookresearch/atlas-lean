/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasRepresentationOrder

namespace MetaMathlibExt
namespace dumontThomasOrderTests

private def twice : Unit → List Unit := fun _ => [(), ()]
private def constantWord : ℤ → Unit := fun _ => ()
private def tailPairs (d : ℕ → ℕ) (i : ℕ) : List Unit × Unit := (List.replicate (d i) (), ())

private theorem binary_admissible (d : ℕ → ℕ) (hd : ∀ i, d i ≤ 1) (k : ℕ) :
    IsLetterAdmissibleSequence twice () (tailPairs d) k := by
  have hpre (i : ℕ) : (tailPairs d i).1 ++ [(tailPairs d i).2] <+: [(), ()] := by
    have h := hd i
    by_cases hz : d i = 0
    · simp [tailPairs, hz]
    · have ho : d i = 1 := by omega
      simp [tailPairs, ho]
  exact ⟨fun i _ => hpre i, hpre k⟩

-- These are two independent finite representation witnesses, not instances of the order lemma.
private theorem rep_four : IsDumontThomasRep twice constantWord 1 4 [0, 1, 0, 0] := by
  let d : ℕ → ℕ := fun i => if i = 2 then 1 else 0
  refine Or.inr (Or.inr (Or.inl ⟨4, 3, tailPairs d, by decide, rfl, by decide,
    binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2, ?_, ?_, ?_⟩))
  all_goals decide

private theorem rep_five : IsDumontThomasRep twice constantWord 1 5 [0, 1, 0, 1] := by
  let d : ℕ → ℕ := fun i => if i = 2 ∨ i = 0 then 1 else 0
  refine Or.inr (Or.inr (Or.inl ⟨5, 3, tailPairs d, by decide, rfl, by decide,
    binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2, ?_, ?_, ?_⟩))
  all_goals decide

private theorem rep_neg_five : IsDumontThomasRep twice constantWord 1 (-5) [1, 0, 1, 1] := by
  let d : ℕ → ℕ := fun i => if i < 2 then 1 else 0
  refine Or.inr (Or.inr (Or.inr ⟨5, 3, tailPairs d, by decide, rfl, by decide, by decide,
    binary_admissible d (fun i => by dsimp [d]; split <;> decide) 2, ?_, ?_, ?_⟩))
  all_goals decide

private theorem rep_neg_four : IsDumontThomasRep twice constantWord 1 (-4) [1, 0, 0] := by
  let d : ℕ → ℕ := fun _ => 0
  refine Or.inr (Or.inr (Or.inr ⟨4, 2, tailPairs d, by decide, rfl, by decide, by decide,
    binary_admissible d (fun _ => by decide) 1, ?_, ?_, ?_⟩))
  all_goals decide

-- Check an equal-length lexicographic comparison and a reversed-length comparison.
example : ComplementRadixLT [0, 1, 0, 0] [0, 1, 0, 1] :=
  Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl,
    List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel Nat.zero_lt_one)))⟩⟩)
example : ComplementRadixLT [1, 0, 1, 1] [1, 0, 0] :=
  Or.inr (Or.inr ⟨rfl, rfl, Or.inl (by decide)⟩)

example (hu : IsPeriodicPointWithGrowingSeed twice constantWord 1) :
    ComplementRadixLT [0, 1, 0, 0] [0, 1, 0, 1] :=
  dumontThomasRep_strictMono twice constantWord 1 hu 4 5 _ _ rep_four rep_five (by decide)

example (hu : IsPeriodicPointWithGrowingSeed twice constantWord 1) :
    ComplementRadixLT [1, 0, 1, 1] [1, 0, 0] :=
  dumontThomasRep_strictMono twice constantWord 1 hu (-5) (-4) _ _
    rep_neg_five rep_neg_four (by decide)

end dumontThomasOrderTests
end MetaMathlibExt
