/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.HerbrandPhiIG

/-!
# Tests for the Herbrand function through `i_G` and its inverse `ψ`

The formula of Fontaine–Ouyang, Proposition 1.70, at `u = 0`, `u = -1` and `u = 1 / 2`, the
inverse `ψ` and the homeomorphism of `[-1, +∞)`, and the uniqueness statement applied to `φ`
itself.
-/

open scoped ENNReal

open IsLocalRing IsDiscreteValuationRing Ideal

section DVR

variable {A B G : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B] {x : B}

/-- At `u = 0`, `∑_s min {i_G(s), 1} = g_0`. -/
example (hx : Algebra.adjoin A {x} = ⊤) :
    ∑ s : G, (min (iG x s : ℝ≥0∞) (ENNReal.ofReal 1)).toReal =
      Nat.card (ramificationGroup G (maximalIdeal B) 0) := by
  have h := herbrandFunction_eq_sum_min_iG (G := G) hx (u := 0) (by norm_num)
  have h0 : (Nat.card (ramificationGroup G (maximalIdeal B) 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [herbrandFunction_zero, zero_add] at h
  field_simp at h
  linarith

/-- At `u = -1` every truncation `min {i_G(s), 0}` vanishes, and the formula reads `-1 = -1`. -/
example (hx : Algebra.adjoin A {x} = ⊤) :
    herbrandFunction G (maximalIdeal B) (-1) =
      1 / (Nat.card (ramificationGroup G (maximalIdeal B) 0) : ℝ) *
        ∑ s : G, (min (iG x s : ℝ≥0∞) (ENNReal.ofReal (-1 + 1))).toReal - 1 :=
  herbrandFunction_eq_sum_min_iG hx le_rfl

/-- At `u = 1 / 2`, `∑_s min {i_G(s), 3 / 2} = g_0 + g_1 / 2`: the first higher ramification group
contributes half of its order. -/
example (hx : Algebra.adjoin A {x} = ⊤) :
    ∑ s : G, (min (iG x s : ℝ≥0∞) (ENNReal.ofReal (1 / 2 + 1))).toReal =
      Nat.card (ramificationGroup G (maximalIdeal B) 0) +
        Nat.card (ramificationGroup G (maximalIdeal B) 1) / 2 := by
  have h := herbrandFunction_eq_sum_min_iG (G := G) hx (u := 1 / 2) (by norm_num)
  have h2 := herbrandFunction_eq G (maximalIdeal B) 0 (u := 1 / 2) (by norm_num) (by norm_num)
  have h0 : (Nat.card (ramificationGroup G (maximalIdeal B) 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add] at h2
  rw [h2] at h
  field_simp at h
  linarith

end DVR

section Group

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] [Finite G] (P : Ideal B)

/-- `ψ(-1) = -1` and `ψ(0) = 0`. -/
example : herbrandPsi G P (-1) = -1 ∧ herbrandPsi G P 0 = 0 :=
  ⟨herbrandPsi_of_le_zero G P (by norm_num), herbrandPsi_of_le_zero G P le_rfl⟩

/-- `ψ` maps `[-1, +∞)` into itself. -/
example {v : ℝ} (hv : -1 ≤ v) : -1 ≤ herbrandPsi G P v := by
  have := (strictMono_herbrandPsi G P).monotone hv
  rwa [herbrandPsi_of_le_zero G P (by norm_num)] at this

/-- The homeomorphism of `[-1, +∞)` followed by its inverse is the identity, and its inverse is
continuous. -/
example (u : Set.Ici (-1 : ℝ)) :
    (herbrandHomeomorph G P).symm (herbrandHomeomorph G P u) = u ∧
      Continuous (herbrandHomeomorph G P).symm :=
  ⟨(herbrandHomeomorph G P).symm_apply_apply u, (herbrandHomeomorph G P).symm.continuous⟩

/-- The uniqueness statement, applied to `φ` itself. -/
example : Set.EqOn (herbrandFunction G P) (herbrandFunction G P) (Set.Ici (-1)) :=
  eqOn_herbrandFunction_of_hasDerivWithinAt G P (continuous_herbrandFunction G P).continuousOn
    (herbrandFunction_neg_one G P) fun u _ => hasDerivWithinAt_herbrandFunction_Ici G P u

end Group
