/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Monomials
import Mathlib.Tactic

/-!
# Faithful lifting of the primitive coproduct to integral tensors
-/

public noncomputable section
open Module Polynomial TensorProduct
open scoped TensorProduct
namespace PolynomialLattice
variable (r : ℕ → ℚ) (hr : ∀ n, r n ≠ 0)

private abbrev readTwo (i j : ℕ) : ℚ[X][X] →ₗ[ℤ] ℚ :=
  ((lcoeff ℚ j).restrictScalars ℤ).comp ((lcoeff ℚ[X] i).restrictScalars ℤ)

lemma tensor_coordinate (w : lattice r ⊗[ℤ] lattice r) (i j : ℕ) :
    let b := monomialBasis r hr
    ((tensorComparison (lattice r) w).coeff i).coeff j =
      ((b.tensorProduct b).repr w (i,j) : ℚ) * (r i * r j) := by
  intro b; let t := b.tensorProduct b
  have e : (readTwo i j).comp (tensorComparison (lattice r)) =
      (LinearMap.toSpanSingleton ℤ ℚ (r i * r j)).comp (t.coord (i,j)) := by
    apply t.ext; rintro ⟨k,l⟩
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]; dsimp only [t, b]
    rw [Basis.tensorProduct_apply, basis_apply, basis_apply]
    change (((tensorComparison (lattice r))
      (generator r k ⊗ₜ[ℤ] generator r l)).coeff i).coeff j = _
    rw [double_monomial]
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl]
  have eq := LinearMap.congr_fun e w
  change ((tensorComparison (lattice r) w).coeff i).coeff j = (t.repr w (i,j)) • (r i * r j) at eq
  exact eq.trans (zsmul_eq_mul ..)

include hr in
lemma tensor_injective : Function.Injective (tensorComparison (lattice r)) := by
  intro u v e; let b := monomialBasis r hr; apply (b.tensorProduct b).repr.injective
  ext ⟨i,j⟩; have eq := tensor_coordinate r hr u i j
  rw [e, tensor_coordinate r hr v] at eq
  exact_mod_cast (mul_right_cancel₀ (mul_ne_zero (hr i) (hr j)) eq).symm

/-- **The primitive coproduct has a unique integral tensor lift on every selected lattice.**
For every element of the lattice specified by any prime-power selection, there is exactly one
integral tensor whose image is that polynomial evaluated at the sum of two variables.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
theorem unique_lift (s : Nat.Primes → ℕ → Bool) :
    let L := lattice (reciprocal (denominator s))
    ∀ f : L, ∃! w, tensorComparison L w = delta f.val := by
  intro L f; have h := admissible s
  have hc := (reciprocal_closed h.pos h.zero h.one).mpr h
  have hm := hc.comul f.val f.property; rw [← tensor_range] at hm
  obtain ⟨w,hw⟩ := hm; exact ⟨w,hw,fun y hy => tensor_injective _
    (fun n => inv_ne_zero (by exact_mod_cast (denom_pos s n).ne')) (hy.trans hw.symm)⟩

end PolynomialLattice
