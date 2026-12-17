/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Algebra_TensorProduct_isDomain_and_isIntegrallyClosed_of_isReduced_fibre.lean`
and
`P2M/Sol/S_Algebra_TensorProduct_isDomain_and_isIntegrallyClosed_of_isReduced_fibre.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Integral closedness in a localization away from an element

If `ϖ` is a nonzerodivisor of a commutative ring `B` and the quotient `B ⧸ (ϖ)` is reduced, then
`B` is integrally closed in its localization away from `ϖ`
(`isIntegrallyClosedIn_of_isReduced_quotient_span_singleton`). Dedekind's squarefree-reduction
criterion in `MathlibExt.RingTheory.DiscreteValuationRing.SquarefreeIntegralClosed` and the
normality of a flat algebra with a reduced special fibre in
`MathlibExt.RingTheory.TensorProduct.ReducedFibreNormality` both rest on it.
-/

@[expose] public section

open Polynomial

private theorem pow_natDegree_mem_of_aeval_scaleRoots_eq_zero {B : Type*} [CommRing B]
    {p : B[X]} (hp : p.Monic) {s b : B} (I : Ideal B) (hs : s ∈ I)
    (h : aeval b (p.scaleRoots s) = 0) : b ^ p.natDegree ∈ I := by
  have hsum : aeval b (p.scaleRoots s) =
      ∑ i ∈ Finset.range ((p.scaleRoots s).natDegree + 1), (p.scaleRoots s).coeff i * b ^ i := by
    rw [aeval_def, eval₂_eq_sum_range]
    rfl
  rw [h, natDegree_scaleRoots, Finset.sum_range_succ, coeff_scaleRoots, Nat.sub_self, pow_zero,
    mul_one, hp.coeff_natDegree, one_mul] at hsum
  have hrest : (∑ i ∈ Finset.range p.natDegree, (p.scaleRoots s).coeff i * b ^ i) ∈ I := by
    refine sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    refine Ideal.mul_mem_right _ _ ?_
    rw [coeff_scaleRoots]
    refine Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_mem_of_mem I hs (p.natDegree - i) (by omega)
  have hb : b ^ p.natDegree =
      -(∑ i ∈ Finset.range p.natDegree, (p.scaleRoots s).coeff i * b ^ i) :=
    eq_neg_of_add_eq_zero_right hsum.symm
  rw [hb]
  exact I.neg_mem_iff.mpr hrest

private theorem mem_span_of_isIntegral_mk' {B : Type*} [CommRing B] (ϖ : B)
    [IsReduced (B ⧸ Ideal.span {ϖ})]
    (L : Type*) [CommRing L] [Algebra B L] [IsLocalization.Away ϖ L]
    (hinj : Function.Injective (algebraMap B L))
    (m : ℕ) (b : B)
    (hz : IsIntegral B (IsLocalization.mk' L b (⟨ϖ ^ (m + 1), m + 1, rfl⟩ :
      Submonoid.powers ϖ))) :
    b ∈ Ideal.span {ϖ} := by
  obtain ⟨p, hp, hpz⟩ := hz
  have h1 := scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero hpz
  rw [aeval_algebraMap_apply L b, map_eq_zero_iff _ hinj] at h1
  have hbn : b ^ p.natDegree ∈ Ideal.span {ϖ} :=
    pow_natDegree_mem_of_aeval_scaleRoots_eq_zero hp (Ideal.span {ϖ})
      (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton ϖ)) (m + 1)
        (Nat.succ_pos m)) h1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply IsReduced.eq_zero
  refine ⟨p.natDegree, ?_⟩
  have := (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {ϖ})).mpr hbn
  simpa only [map_pow] using this

/-- **Integral closedness in a localization away from an element.** Let `ϖ` be a nonzerodivisor of
a commutative ring `B` such that `B ⧸ (ϖ)` is reduced, and let `L` be the localization of `B`
away from `ϖ`. Then `B` is integrally closed in `L`: if `b / ϖ ^ (m + 1)` is integral over `B`,
a power of `b` lies in `(ϖ)`, so `b` does, and the fraction equals one with denominator
`ϖ ^ m`. -/
theorem isIntegrallyClosedIn_of_isReduced_quotient_span_singleton
    {B : Type*} [CommRing B] (ϖ : B) (hϖ : ϖ ∈ nonZeroDivisors B)
    [IsReduced (B ⧸ Ideal.span {ϖ})]
    (L : Type*) [CommRing L] [Algebra B L] [IsLocalization.Away ϖ L] :
    IsIntegrallyClosedIn B L := by
  have hle : Submonoid.powers ϖ ≤ nonZeroDivisors B := (Submonoid.powers_le).mpr hϖ
  have hinj : Function.Injective (algebraMap B L) := IsLocalization.injective L hle
  rw [isIntegrallyClosedIn_iff]
  refine ⟨hinj, ?_⟩
  suffices key : ∀ (m : ℕ) (b : B),
      IsIntegral B (IsLocalization.mk' L b (⟨ϖ ^ m, m, rfl⟩ : Submonoid.powers ϖ)) →
      ∃ y, algebraMap B L y = IsLocalization.mk' L b (⟨ϖ ^ m, m, rfl⟩ : Submonoid.powers ϖ) by
    intro z hz
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers ϖ) z
    obtain ⟨_, m, rfl⟩ := s
    exact key m b hz
  intro m
  induction m with
  | zero =>
    intro b _
    refine ⟨b, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    simp
  | succ m ih =>
    intro b hz
    have hb : b ∈ Ideal.span {ϖ} := mem_span_of_isIntegral_mk' ϖ L hinj m b hz
    obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have heq : IsLocalization.mk' L (b' * ϖ) (⟨ϖ ^ (m + 1), m + 1, rfl⟩ :
        Submonoid.powers ϖ) =
        IsLocalization.mk' L b' (⟨ϖ ^ m, m, rfl⟩ : Submonoid.powers ϖ) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [pow_succ]
      ring
    rw [heq] at hz ⊢
    exact ih b' hz
