/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.HerbrandTheorem

/-!
# Tests for Herbrand's theorem

Herbrand's theorem at `u = 0` (the inertia group of `G` maps onto that of `Q`) and at `u = -1`,
and `i_G` along a coset.
-/

open IsLocalRing IsDiscreteValuationRing

section Herbrand

variable {A B C : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A C] [Algebra C B] [Algebra A B]
  [IsScalarTower A C B] [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)]
  [Module.Finite C B] [Module.Flat C B]
  [Algebra.HasSeparableResidueFieldsAt C B (maximalIdeal C)]
  {G Q : Type*} [Group G] [Finite G] [Group Q] [MulSemiringAction G B]
  [MulSemiringAction Q C] [SMulCommClass G A B] [SMulCommClass Q A C] {x : B} {y : C}

/-- At `u = 0`: `π(G_0) = Q_0`, the inertia group maps onto the inertia group. -/
example (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    (Ideal.ramificationGroup G (maximalIdeal B) 0).map π =
      Ideal.ramificationGroup Q (maximalIdeal C) 0 := by
  have h := map_ramificationGroup_eq_ramificationGroup_herbrandFunction π hπ hsurj hx hy 0
  rwa [Ideal.herbrandFunction_zero, Int.ceil_zero] at h

/-- At `u = -1`: `π(G) = Q`, consistent with the surjectivity of `π`. -/
example (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    (⊤ : Subgroup G).map π = ⊤ := by
  have h := map_ramificationGroup_eq_ramificationGroup_herbrandFunction π hπ hsurj hx hy (-1)
  have hc : ⌈(-1 : ℝ)⌉ = -1 := by
    have := Int.ceil_intCast (R := ℝ) (-1)
    push_cast at this
    exact this
  rwa [Ideal.herbrandFunction_neg_one, hc, Ideal.ramificationGroup_neg_one,
    Ideal.ramificationGroup_neg_one] at h

end Herbrand

/-- Along a coset: if `i_G(s t) ≤ i_G(s) ≤ i_G(t)`, then `i_G(s t) = i_G(s)`. -/
example {B G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group G]
    [MulSemiringAction G B] (x : B) {s t : G} (h : iG x (s * t) ≤ iG x s)
    (ht : iG x s ≤ iG x t) : iG x (s * t) = iG x s := by
  rw [iG_mul_eq_min x h, min_eq_right ht]
