/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.VanDerWaerdenQuantitative

/-! Concrete checks of the zero-based forcing convention and the avoidance bound. -/

open MetaMathlibExt MetaMathlibExt.VanDerWaerdenQuantitative

namespace VanDerWaerdenQuantitativeTest

private theorem forces_singleton (r : ℕ) : ForcesProgression r 1 1 := by
  refine (forcesProgression_iff r 1 1).mpr ⟨by decide, fun c => ?_⟩
  refine (hasProgression_iff c 1 1).mpr ⟨0, 1, by decide, by decide, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  rfl

-- A singleton at the left endpoint is a valid progression; the size must be positive.
example : vanDerWaerdenNumber 2 1 = 1 := by
  have hw := (isLeast_forcingSizes ⟨1, forces_singleton 2⟩).1
  have hpos := ((forcesProgression_iff 2 1 _).mp hw).1
  have hle := number_le_of_forces (forces_singleton 2)
  omega

private def colors (i : ℕ) : Fin 2 := if i = 0 then 0 else 1

-- There is only one positive-step pair in `[0, 2)`, and these colors separate it.
private theorem avoids_pair : ¬ HasProgression colors 2 2 := by
  intro h
  obtain ⟨a, d, hd, hend, hc⟩ := (hasProgression_iff colors 2 2).mp h
  have ha : a = 0 := by omega
  have hstep : d = 1 := by omega
  subst a
  subst d
  have h01 := hc 1 (by decide)
  exact (by decide : colors 1 ≠ colors 0) h01

private theorem forces_pair : ForcesProgression 2 2 3 := by
  refine (forcesProgression_iff 2 2 3).mpr ⟨by decide, fun c => ?_⟩
  have fromPair (a d : ℕ) (hd : 0 < d) (hb : a + d < 3) (he : c (a + d) = c a) :
      HasProgression c 2 3 := by
    refine (hasProgression_iff c 2 3).mpr ⟨a, d, hd, by simpa using hb, ?_⟩
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simp
    · simpa using he
  have hpair : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
    by_contra! h
    have h01 : (c 0).val ≠ (c 1).val := fun e => h.1 (Fin.ext e)
    have h02 : (c 0).val ≠ (c 2).val := fun e => h.2.1 (Fin.ext e)
    have h12 : (c 1).val ≠ (c 2).val := fun e => h.2.2 (Fin.ext e)
    omega
  rcases hpair with h | h | h
  · exact fromPair 0 1 (by decide) (by decide) h.symm
  · exact fromPair 0 2 (by decide) (by decide) h.symm
  · exact fromPair 1 1 (by decide) (by decide) h.symm

-- Two colors avoid the pair on two points, but not on three points.
example : vanDerWaerdenNumber 2 2 = 3 := by
  have hlt := lt_number_of_avoids ⟨3, forces_pair⟩ avoids_pair
  have hle := number_le_of_forces forces_pair
  omega

-- An interval of size zero cannot even contain a singleton progression.
example : ¬ HasProgression colors 1 0 := by
  intro h
  obtain ⟨_, _, _, hclose, _⟩ := (hasProgression_iff colors 1 0).mp h
  exact (Nat.not_lt_zero _) hclose

end VanDerWaerdenQuantitativeTest
