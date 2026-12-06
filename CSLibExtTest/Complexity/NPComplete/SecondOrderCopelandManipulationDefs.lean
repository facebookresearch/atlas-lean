/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationDefs

namespace MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SecondOrderCopelandManipulationInstance) :
    secondOrderCopelandManipulationDec (bitEncode i) = true ↔ WellFormed i ∧ SecondOrderCopelandManipulationFeasible i := by
  simp [secondOrderCopelandManipulationDec, bitDecode_bitEncode]

/-- The order of the candidates of `[0]` by their names. -/
private def byName (i : SecondOrderCopelandManipulationInstance) :
    MathlibExt.Order.StrictTotalOrder (Candidate i) :=
  ⟨fun a b => a.1 < b.1, fun a => lt_irrefl a.1, fun h h' => lt_trans h h', fun h =>
    lt_or_gt_of_ne fun h' => h (Subtype.ext h')⟩

/-- With a single candidate, no other candidate can beat it. -/
private theorem isUniqueWinner_single (P : Profile (Candidate (([0], [], 0) :
    SecondOrderCopelandManipulationInstance)) (Fin 1)) (p) : IsUniqueWinner P p := by
  intro q hq
  exact absurd (Subtype.ext (by
    have h1 := q.2; have h2 := p.2
    simp only [List.mem_singleton] at h1 h2
    rw [h1, h2])) hq

/-- With one candidate and no voters, the manipulator's candidate wins. -/
example :
    secondOrderCopelandManipulationDec
        (bitEncode (([0], [], 0) : SecondOrderCopelandManipulationInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, by simp, fun _ => byName _,
    fun k => k.elim0, isUniqueWinner_single _ _⟩

/-- A distinguished candidate outside the candidate list is malformed and has no winner. -/
example :
    ¬ SecondOrderCopelandManipulationFeasible
        (([0], [], 5) : SecondOrderCopelandManipulationInstance) ∧
      secondOrderCopelandManipulationDec
        (bitEncode (([0], [], 5) : SecondOrderCopelandManipulationInstance)) = false := by
  have hw : ¬ WellFormed (([0], [], 5) : SecondOrderCopelandManipulationInstance) := by
    unfold WellFormed; decide
  exact ⟨fun ⟨hp, _⟩ => absurd hp (by decide),
    by simp [secondOrderCopelandManipulationDec, bitDecode_bitEncode, hw]⟩

/-- A ballot that is not a ranking of the candidates is malformed, although the manipulator's
candidate still wins. -/
example :
    SecondOrderCopelandManipulationFeasible
        (([0], [[]], 0) : SecondOrderCopelandManipulationInstance) ∧
      secondOrderCopelandManipulationDec
        (bitEncode (([0], [[]], 0) : SecondOrderCopelandManipulationInstance)) = false := by
  have hw : ¬ WellFormed (([0], [[]], 0) : SecondOrderCopelandManipulationInstance) := by
    unfold WellFormed; decide
  have hsub : ∀ a b : Candidate (([0], [[]], 0) : SecondOrderCopelandManipulationInstance),
      a = b := fun a b => Subtype.ext (by
    have h1 := a.2; have h2 := b.2
    simp only [List.mem_singleton] at h1 h2
    rw [h1, h2])
  let none : MathlibExt.Order.StrictTotalOrder
      (Candidate (([0], [[]], 0) : SecondOrderCopelandManipulationInstance)) :=
    ⟨fun _ _ => False, fun _ h => h, fun h _ => h, fun h => absurd (hsub _ _) h⟩
  refine ⟨⟨by simp, fun _ => none, fun k a b => ?_, fun q hq => absurd (hsub _ _) hq⟩,
    by simp [secondOrderCopelandManipulationDec, bitDecode_bitEncode, hw]⟩
  have hk : k = ⟨0, by decide⟩ :=
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _
  subst hk
  simp [none]

/-- A lone continuation bit is a truncated instance encoding. -/
example : secondOrderCopelandManipulationDec [true] = false := by
  have h : bitDecode (α := SecondOrderCopelandManipulationInstance) [true] = none := rfl
  simp [secondOrderCopelandManipulationDec, h]

end MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
