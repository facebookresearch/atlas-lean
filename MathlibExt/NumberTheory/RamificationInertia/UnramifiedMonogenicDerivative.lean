/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Etale
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Finite unramified extensions are monogenic with invertible derivative

Let `A` be a discrete valuation ring with fraction field `K`, `Ω / K` a field extension and `E` an
intermediate field whose integral closure `𝒪_E` of `A` is a discrete valuation ring and a finite
`A`-module. If `E` is finite unramified relative to `A` (`IntermediateField.IsFiniteUnramified`),
then `𝒪_E = A[β]` for some `β` at which the derivative of its minimal polynomial over `A` is a
unit of `𝒪_E`
(`IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative`).

The integral closure `𝒪_E` is a finite, torsion-free, hence free and flat, local `A`-algebra, of
finite presentation as `A` is Noetherian, and formally unramified, so it is étale over `A`
(Mathlib's `Algebra.Etale.of_formallyUnramified_of_flat`). Mathlib's
`IsLocalRing.exists_adjoin_eq_top` gives a generator `β`, and
`IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top` makes the derivative of its minimal
polynomial a unit at `β`.

## Main results

* `IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08): proof of Proposition 7.50, p. 128; footnote 10,
  p. 127; Corollary 7.42, p. 124.
-/

@[expose] public section

open IsLocalRing Polynomial

/-- **Finite unramified extensions are monogenic with invertible derivative.** Let `A` be a
discrete valuation ring with fraction field `K`, `Ω / K` a field extension, and `E` an
intermediate field whose integral closure `𝒪_E` of `A` is a discrete valuation ring and a finite
`A`-module. If `E` is finite unramified relative to `A`, then there is `β : 𝒪_E` with
`A[β] = 𝒪_E` such that `g'(β)` is a unit of `𝒪_E`, where `g` is the minimal polynomial of `β` over
`A`. -/
theorem IntermediateField.IsFiniteUnramified.exists_adjoin_eq_top_isUnit_aeval_derivative
    {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
    [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] {E : IntermediateField K Ω}
    [IsDiscreteValuationRing (integralClosure A E)] [Module.Finite A (integralClosure A E)]
    (hE : IsFiniteUnramified A E) :
    ∃ β : integralClosure A E, Algebra.adjoin A {β} = ⊤ ∧
      IsUnit (aeval β (derivative (minpoly A β))) := by
  set B := integralClosure A E
  have : Algebra.FormallyUnramified A B := hE.2
  have hinj : Function.Injective (algebraMap A B) := by
    have h : Function.Injective (algebraMap A E) := by
      rw [IsScalarTower.algebraMap_eq A K E]
      exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
    intro a b hab
    apply h
    rw [IsScalarTower.algebraMap_apply A B E a, IsScalarTower.algebraMap_apply A B E b, hab]
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_faithfulSMul.mpr ‹_›
  -- `𝒪_E` is étale over `A`.
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType B)
  have : Algebra.Etale A B := Algebra.Etale.of_formallyUnramified_of_flat
  obtain ⟨β, hβ⟩ := IsLocalRing.exists_adjoin_eq_top (R := A) (S := B)
  exact ⟨β, hβ, IsLocalRing.isUnit_aeval_derivative_minpoly_of_adjoin_eq_top hβ⟩
