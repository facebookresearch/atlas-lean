/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.HerbrandUpper

/-!
# Tests for the transitivity of the Herbrand functions and the upper numbering of a quotient

The transitivity of `φ` and `ψ` at a point, and the compatibility of the upper numbering with
quotients at `v = 0` (inertia onto inertia) and at `v = -1`.
-/

open IsLocalRing IsDiscreteValuationRing

variable {A B C : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A C] [Algebra C B] [Algebra A B]
  [IsScalarTower A C B] [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)]
  [Module.Finite C B] [Module.Flat C B]
  [Algebra.HasSeparableResidueFieldsAt C B (maximalIdeal C)]
  {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] [MulSemiringAction G B]
  [MulSemiringAction Q C] [SMulCommClass G A B] [SMulCommClass Q A C] {x : B} {y : C}

/-- `φ_{L/K}(u) = φ_{K'/K}(φ_{L/K'}(u))` and `ψ_{L/K}(v) = ψ_{L/K'}(ψ_{K'/K}(v))`. -/
example (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (u v : ℝ) :
    Ideal.herbrandFunction G (maximalIdeal B) u =
        Ideal.herbrandFunction Q (maximalIdeal C)
          (Ideal.herbrandFunction π.ker (maximalIdeal B) u) ∧
      Ideal.herbrandPsi G (maximalIdeal B) v =
        Ideal.herbrandPsi π.ker (maximalIdeal B) (Ideal.herbrandPsi Q (maximalIdeal C) v) :=
  ⟨congrFun (herbrandFunction_eq_comp π hπ hsurj hx hy) u,
    congrFun (herbrandPsi_eq_comp π hπ hsurj hx hy) v⟩

/-- At `v = 0`: `π(G^0) = Q^0`, the inertia group maps onto the inertia group. -/
example (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    (Ideal.ramificationGroup G (maximalIdeal B) 0).map π =
      Ideal.ramificationGroup Q (maximalIdeal C) 0 := by
  have h := map_upperRamificationGroup_eq π hπ hsurj hx hy 0
  rwa [Ideal.upperRamificationGroup_zero, Ideal.upperRamificationGroup_zero] at h

/-- At `v = -1`: `π(G) = Q`, consistent with the surjectivity of `π`. -/
example (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) :
    (⊤ : Subgroup G).map π = ⊤ := by
  have h := map_upperRamificationGroup_eq π hπ hsurj hx hy (-1)
  rwa [Ideal.upperRamificationGroup_neg_one, Ideal.upperRamificationGroup_neg_one] at h
