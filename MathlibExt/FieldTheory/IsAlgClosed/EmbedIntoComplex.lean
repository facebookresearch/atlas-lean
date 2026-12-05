/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Embedding a field of cardinality at most `𝔠` into `ℂ`

Let `K` be a countable field with a ring map `σ : K → ℂ`, and let `F` be a field extension of `K` of
cardinality at most the continuum. Then `σ` extends to a ring map `F → ℂ`.

## Main results

* `exists_ringHom_complex_comp_algebraMap_eq`.
-/

public section

open Cardinal

universe u v

-- A countable field `K` with a field extension `F` of cardinality at most `𝔠` and a ring map
-- `σ : K → ℂ`: `σ` extends to `F`. A transcendence basis of `F` over `K` injects into one of `ℂ`
-- over `K`, which has cardinality `𝔠`; the resulting embedding of the subalgebra it generates
-- extends to the algebraic extension `F` since `ℂ` is algebraically closed.
theorem exists_ringHom_complex_comp_algebraMap_eq {K : Type u} {F : Type v} [Field K]
    [Countable K] [Field F] [Algebra K F] (hF : #F ≤ 𝔠) (σ : K →+* ℂ) :
    ∃ ι : F →+* ℂ, ι.comp (algebraMap K F) = σ := by
  let : Algebra K ℂ := σ.toAlgebra
  have : FaithfulSMul K ℂ := (faithfulSMul_iff_algebraMap_injective K ℂ).2 σ.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K ℂ
  have hct : #ℂ = #t := by
    simpa using IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
      (Subtype.val : t → ℂ) ht Cardinal.mk_le_aleph0
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.lift.{0} #s ≤ Cardinal.lift.{v} #t := by
    rw [← hct, Cardinal.mk_complex, Cardinal.lift_continuum]
    calc Cardinal.lift.{0} #s ≤ Cardinal.lift.{0} #F := Cardinal.lift_le.2 (Cardinal.mk_set_le s)
      _ ≤ Cardinal.lift.{0} 𝔠 := Cardinal.lift_le.2 hF
      _ = 𝔠 := Cardinal.lift_continuum
  obtain ⟨j⟩ := Cardinal.lift_mk_le'.1 hst
  let A := Algebra.adjoin K (Set.range (Subtype.val : s → F))
  have hind : AlgebraicIndependent K ((Subtype.val : t → ℂ) ∘ j) := ht.1.comp j j.injective
  let φ : A →ₐ[K] ℂ := (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ j)).comp
    hs.1.aevalEquiv.symm.toAlgHom
  have hφ : Function.Injective φ :=
    (show Function.Injective (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ j)) from hind).comp
      hs.1.aevalEquiv.symm.injective
  let : Algebra A ℂ := φ.toRingHom.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).2 hφ
  have : Algebra.IsAlgebraic A F := hs.isAlgebraic
  let ψ : F →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, RingHom.ext fun c => ?_⟩
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K A F c]
  exact (ψ.commutes _).trans (φ.commutes c)
