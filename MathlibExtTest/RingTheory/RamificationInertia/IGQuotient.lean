/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.RamificationInertia.IGQuotient

/-!
# Tests for the function `i_G` of a quotient

The bound `i_G(s) ≤ e' · i_{G/H}(π s)` (the term `t = 1` of the coset sum), the fibre sum as a
coset sum, and `i_G` of an inverse.
-/

open IsLocalRing IsDiscreteValuationRing

section Quotient

variable {A B C : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A C] [Algebra C B] [Algebra A B]
  [IsScalarTower A C B] [Module.IsTorsionFree C B] [IsLocalHom (algebraMap C B)]
  {G Q : Type*} [Group G] [Group Q] [MulSemiringAction G B] [MulSemiringAction Q C]
  [SMulCommClass G A B] {x : B} {y : C}

/-- `i_G(s) ≤ e' · i_{G/H}(π s)`: the coset sum contains the term `t = 1`. -/
example (π : G →* Q) [Fintype π.ker] [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (s : G) :
    iG x s ≤ ((maximalIdeal B).ramificationIdx C : ℕ∞) * iG y (π s) := by
  rw [ramificationIdx_mul_iG_map π hπ hx hy s]
  have h := Finset.single_le_sum (f := fun t : π.ker => iG x (s * t))
    (fun _ _ => zero_le) (Finset.mem_univ 1)
  simpa using h

/-- The fibre of `π` over `π s` gives the same sum as the coset `s · π.ker`. -/
example [Fintype G] [DecidableEq Q] (π : G →* Q) [IsGaloisGroup π.ker C B]
    (hπ : ∀ (s : G) (c : C), algebraMap C B (π s • c) = s • algebraMap C B c)
    (hsurj : Function.Surjective π)
    (hx : Algebra.adjoin A {x} = ⊤) (hy : Algebra.adjoin A {y} = ⊤) (s : G) :
    ∑ s' : G with π s' = π s, iG x s' = ∑ t : π.ker, iG x (s * t) := by
  rw [← ramificationIdx_mul_iG_eq_sum π hπ hsurj hx hy, ramificationIdx_mul_iG_map π hπ hx hy]

end Quotient

/-- `i_G(s⁻¹ t⁻¹) = i_G(t s)`. -/
example {B G : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Group G]
    [MulSemiringAction G B] (x : B) (s t : G) : iG x (s⁻¹ * t⁻¹) = iG x (t * s) := by
  rw [← mul_inv_rev, iG_inv]
