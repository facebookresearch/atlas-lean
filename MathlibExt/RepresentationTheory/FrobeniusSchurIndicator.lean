/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Irreducible

/-!
# The Frobenius–Schur indicator

A finite-dimensional irreducible complex representation is of exactly one of three types:
complex (not self-dual), real (with a nondegenerate invariant symmetric bilinear form),
or quaternionic (with a nondegenerate invariant skew-symmetric bilinear form). The
Frobenius–Schur indicator is respectively `0`, `1`, or `-1`. This classification does not
require the group to be finite.

We encode a perfect invariant pairing by its bijective adjoint `e : ρ.Equiv ρ.dual`,
with form value `e x y` at `(x, y)`. In finite dimension, perfectness is equivalent to
nondegeneracy. The adjoint intertwines exactly when the form is invariant under the action on
both arguments. Conversely, the bijective adjoint of such a form gives an equivalence via
`Representation.IntertwiningMap.ofBijective`.

## References

* P. Etingof et al., *Introduction to Representation Theory*, §4.1, Definition 4.3.
* V. Serganova, *Representation Theory*, week 5, Lemmas 1.1 and 1.3 (invariant forms).
-/

public section

namespace Representation

section InvariantForms

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
variable (ρ : Representation k G V)

/-- A bilinear form intertwines the action and its contragredient precisely when it is invariant
under the action on both arguments. -/
theorem isIntertwiningMap_dual_iff_invariant (B : LinearMap.BilinForm k V) :
    IsIntertwiningMap ρ ρ.dual B ↔ ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  constructor
  · intro h g x y
    have hxy := congrArg (fun l : Module.Dual k V => l (ρ g y)) (h.isIntertwining g x)
    change B (ρ g x) (ρ g y) = B x (ρ g⁻¹ (ρ g y)) at hxy
    simpa only [ρ.inv_self_apply] using hxy
  · intro h
    refine ⟨fun g x => LinearMap.ext fun y => ?_⟩
    change B (ρ g x) y = B x (ρ g⁻¹ y)
    simpa only [ρ.self_inv_apply] using h g x (ρ g⁻¹ y)

end InvariantForms

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V)

/-- A representation is of complex type if it is not isomorphic to its dual representation. -/
@[expose]
def IsComplexType : Prop := ¬ Nonempty (Equiv ρ ρ.dual)

/-- A representation is of real type if it admits an invariant symmetric bilinear form whose
adjoint is bijective. In finite dimension this is equivalent to nondegeneracy. The equivalence
`e` is the adjoint of the form `(x, y) ↦ e x y`. -/
@[expose]
def IsRealType : Prop := ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = e y x

/-- A representation is of quaternionic type if it admits an invariant skew-symmetric bilinear
form whose adjoint is bijective. In finite dimension this is equivalent to nondegeneracy. The
adjoint `e` evaluates to the form `(x, y) ↦ e x y`. -/
@[expose]
def IsQuaternionicType : Prop := ∃ e : Equiv ρ ρ.dual, ∀ x y : V, e x y = -(e y x)

/-- The integer Frobenius–Schur indicator of a finite-dimensional irreducible complex
representation: `0` for complex type, `1` for real type, and `-1` for quaternionic type. -/
noncomputable def frobeniusSchurIndicator [FiniteDimensional ℂ V] [IsIrreducible ρ] : ℤ := by
  classical
  exact if ρ.IsComplexType then 0 else if ρ.IsRealType then 1 else -1

variable {ρ}

private def transposeIntertwiningMap (f : IntertwiningMap ρ ρ.dual) :
    IntertwiningMap ρ ρ.dual := by
  have h := (ρ.isIntertwiningMap_dual_iff_invariant f.toLinearMap).mp ⟨f.isIntertwining⟩
  refine f.toLinearMap.flip.intertwiningMap_of_isIntertwiningMap ρ ρ.dual ?_
  exact ((ρ.isIntertwiningMap_dual_iff_invariant f.toLinearMap.flip).mpr
    (fun g x y => by simpa only [LinearMap.flip_apply] using h g y x)).isIntertwining

private theorem transposeIntertwiningMap_apply (f : IntertwiningMap ρ ρ.dual) (x y : V) :
    transposeIntertwiningMap f x y = f y x := by
  simp only [transposeIntertwiningMap, LinearMap.toIntertwiningMap, LinearMap.flip_apply,
    IntertwiningMap.toLinearMap_apply]

variable [FiniteDimensional ℂ V] [IsIrreducible ρ]

-- Compose with the inverse of the chosen self-duality to use Schur's lemma on `ρ` alone.
private theorem exists_apply_eq_mul (e : Equiv ρ ρ.dual) (f : IntertwiningMap ρ ρ.dual) :
    ∃ c : ℂ, ∀ x y : V, f x y = c * e x y := by
  have hSchur : Function.Bijective (algebraMap ℂ (IntertwiningMap ρ ρ)) :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  obtain ⟨c, hc⟩ := hSchur.surjective (e.symm.toIntertwiningMap.comp f)
  refine ⟨c, fun x y => ?_⟩
  have hx : c • x = e.symm (f x) := by
    simpa [IntertwiningMap.smul_apply] using
      congrArg (fun u : IntertwiningMap ρ ρ => u x) hc
  have hfx : f x = c • e x := calc
    f x = e (e.symm (f x)) := (e.apply_symm_apply (f x)).symm
    _ = e (c • x) := congrArg (fun v : V => e v) hx.symm
    _ = c • e x := map_smul e c x
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun l : Module.Dual ℂ V => l y) hfx

private theorem exists_equiv_apply_ne_zero (e : Equiv ρ ρ.dual) : ∃ x y : V, e x y ≠ 0 := by
  by_contra h
  have hV (x : V) : x = 0 := by
    apply e.toLinearEquiv.injective
    apply LinearMap.ext
    intro y
    have hz : e x y = 0 := Classical.byContradiction fun hn => h ⟨x, y, hn⟩
    change e x y = e 0 y
    simpa only [map_zero, LinearMap.zero_apply] using hz
  have hSchur : Function.Bijective (algebraMap ℂ (IntertwiningMap ρ ρ)) :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  have h01 : algebraMap ℂ (IntertwiningMap ρ ρ) 0 = algebraMap ℂ (IntertwiningMap ρ ρ) 1 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp only [hV x, map_zero]
  exact zero_ne_one (hSchur.injective h01)

private theorem equiv_symm_or_skew (e : Equiv ρ ρ.dual) :
    (∀ x y : V, e x y = e y x) ∨ (∀ x y : V, e x y = -(e y x)) := by
  obtain ⟨c, hc⟩ := exists_apply_eq_mul e (transposeIntertwiningMap e.toIntertwiningMap)
  have hflip (x y : V) : e y x = c * e x y := by
    simpa only [transposeIntertwiningMap_apply, Equiv.coe_toIntertwiningMap] using hc x y
  -- Applying the transpose twice returns the original form. Evaluate at a nonzero entry.
  obtain ⟨x, y, hxy⟩ := exists_equiv_apply_ne_zero e
  have hcc : c * c = 1 := by
    apply mul_right_cancel₀ hxy
    calc
      (c * c) * e x y = c * (c * e x y) := mul_assoc _ _ _
      _ = c * e y x := congrArg (c * ·) (hflip x y).symm
      _ = 1 * e x y := by rw [← hflip y x, one_mul]
  have hz : (c - 1) * (c + 1) = 0 := by
    rw [sub_mul, mul_add, mul_one, one_mul, hcc, add_comm 1 c, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · have hc1 : c = 1 := sub_eq_zero.mp h
    exact Or.inl fun u v => by simpa only [hc1, one_mul] using hflip v u
  · have hcneg : c = -1 := calc
      c = (c + 1) + (-1) := by simp [add_assoc]
      _ = -1 := by rw [h, zero_add]
    exact Or.inr fun u v => by simpa only [hcneg, neg_one_mul] using hflip v u

private theorem not_isQuaternionicType_of_isRealType (hr : ρ.IsRealType) :
    ¬ ρ.IsQuaternionicType := by
  rintro ⟨f, hf⟩
  obtain ⟨e, he⟩ := hr
  obtain ⟨c, hc⟩ := exists_apply_eq_mul e f.toIntertwiningMap
  have hscale (x y : V) : f x y = c * e x y := by
    simpa only [Equiv.coe_toIntertwiningMap] using hc x y
  obtain ⟨x, y, hxy⟩ := exists_equiv_apply_ne_zero f
  have hsym : f x y = f y x := by rw [hscale x y, hscale y x, he x y]
  have hneg : f x y = -(f x y) := (hf x y).trans (congrArg Neg.neg hsym.symm)
  have htwo : (2 : ℂ) * f x y = 0 := by
    rw [two_mul]
    calc
      f x y + f x y = -(f x y) + f x y := congrArg (fun z => z + f x y) hneg
      _ = 0 := neg_add_cancel _
  exact (mul_ne_zero (NeZero.ne (2 : ℂ)) hxy) htwo

private theorem isQuaternionicType_iff :
    ρ.IsQuaternionicType ↔ ¬ ρ.IsComplexType ∧ ¬ ρ.IsRealType := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨fun hc => hc ⟨e⟩, fun hr => not_isQuaternionicType_of_isRealType hr ⟨e, he⟩⟩
  · rintro ⟨hc, hr⟩
    have hsd : Nonempty (Equiv ρ ρ.dual) := Classical.byContradiction hc
    obtain ⟨e⟩ := hsd
    rcases equiv_symm_or_skew e with h | h
    · exact (hr ⟨e, h⟩).elim
    · exact ⟨e, h⟩

variable (ρ)

/-- The Frobenius–Schur indicator is zero exactly for representations of complex type. -/
theorem frobeniusSchurIndicator_eq_zero_iff :
    ρ.frobeniusSchurIndicator = 0 ↔ ρ.IsComplexType := by
  classical
  by_cases hc : ρ.IsComplexType
  · simp [frobeniusSchurIndicator, hc]
  · by_cases hr : ρ.IsRealType <;> simp [frobeniusSchurIndicator, hc, hr]

/-- The Frobenius–Schur indicator is one exactly for representations of real type. -/
theorem frobeniusSchurIndicator_eq_one_iff :
    ρ.frobeniusSchurIndicator = 1 ↔ ρ.IsRealType := by
  classical
  by_cases hr : ρ.IsRealType
  · obtain ⟨e, _⟩ := hr
    have hc : ¬ ρ.IsComplexType := fun h => h ⟨e⟩
    have hr' : ρ.IsRealType := ⟨e, ‹∀ x y : V, e x y = e y x›⟩
    simp [frobeniusSchurIndicator, hc, hr']
  · have hi : ρ.frobeniusSchurIndicator ≠ 1 := by
      by_cases hc : ρ.IsComplexType
      · rw [frobeniusSchurIndicator, ite_eq_left hc]
        decide
      · rw [frobeniusSchurIndicator, ite_eq_right hc, ite_eq_right hr]
        decide
    simp [hi, hr]

/-- The Frobenius–Schur indicator is minus one exactly for representations of quaternionic type. -/
theorem frobeniusSchurIndicator_eq_neg_one_iff :
    ρ.frobeniusSchurIndicator = -1 ↔ ρ.IsQuaternionicType := by
  classical
  rw [isQuaternionicType_iff]
  by_cases hc : ρ.IsComplexType
  · have hi : ρ.frobeniusSchurIndicator ≠ -1 := by
      rw [frobeniusSchurIndicator, ite_eq_left hc]
      decide
    simp [hi, hc]
  · by_cases hr : ρ.IsRealType
    · have hi : ρ.frobeniusSchurIndicator ≠ -1 := by
        rw [frobeniusSchurIndicator, ite_eq_right hc, ite_eq_left hr]
        decide
      simp [hi, hc, hr]
    · simp [frobeniusSchurIndicator, hc, hr]

/-- The Frobenius–Schur indicator takes only the three values `0`, `1`, and `-1`. -/
theorem frobeniusSchurIndicator_eq_zero_or_eq_one_or_eq_neg_one :
    ρ.frobeniusSchurIndicator = 0 ∨ ρ.frobeniusSchurIndicator = 1 ∨
      ρ.frobeniusSchurIndicator = -1 := by
  classical
  by_cases hc : ρ.IsComplexType
  · simp [frobeniusSchurIndicator, hc]
  · by_cases hr : ρ.IsRealType <;> simp [frobeniusSchurIndicator, hc, hr]

end Representation
