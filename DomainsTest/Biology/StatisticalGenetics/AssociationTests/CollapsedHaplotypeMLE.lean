/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.CollapsedHaplotypeMLE
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for collapsed-data haplotype reconstruction

Instantiates `WantedExt.Biology.CollapsedHaplotypeMLEWanted.collapsedHaplotypeMLE_spec`
on a non-degenerate sample: three collapsed vectors on two loci, mixed at every
locus, with a uniform population law. Checks each part of the statement: the
collapsed-pool power law, the sample-proportion identity with Bernoulli
maximality, and the empirical collapsed law with its Möbius-inversion estimate.

Source: A. Y. Kuk, X. Li, J. Xu and J. Xu, "An EM algorithm based on an internal list
for estimating haplotype distributions of rare variants from pooled genotype data",
*BMC Genetics* 14:82 (2013), Methods, Eq. 1,
https://doi.org/10.1186/1471-2156-14-82, PMCID: PMC3847674.
-/

namespace DomainsTest.Biology.CollapsedHaplotypeMLE

open WantedExt.Biology.CollapsedHaplotypeMLEWanted
open MathlibExt.Probability.Statistics.BernoulliMLE

/-- Three collapsed vectors on two loci: `[F,F]`, `[T,F]`, `[F,T]`. -/
private def z0 : Fin 3 → Haplotype 2 :=
  fun i l => decide (i.val = 1 ∧ l.val = 0 ∨ i.val = 2 ∧ l.val = 1)

/-- A mixed haplotype: `[F,T]`. -/
private def y01 : Haplotype 2 := fun l => decide (l.val = 1)

/-- The uniform law on two-locus haplotypes. -/
private noncomputable def f0 : PMF (Haplotype 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 4 : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num)]
    have hcard : Fintype.card (Haplotype 2) = 4 := by decide
    rw [Finset.sum_const, Finset.card_univ, hcard]
    have h4 : (4 : ℕ) • (1 / 4 : ℝ) = 1 := by norm_num [nsmul_eq_mul]
    rw [h4, ENNReal.ofReal_one])

/-- Locus `0` is `false` in two of the three samples. -/
private theorem count0 : zeroCount z0 {0} = 2 := by
  classical
  have hzs : ∀ i : Fin 3, zeroSample z0 {0} i = true
      ↔ (∀ l ∈ ({0} : Finset (Fin 2)), z0 i l = false) := by
    intro i
    have h1 : zeroSample z0 {0} i = true ↔ zeroOn (z0 i) {0} := by
      simp only [zeroSample]
      constructor
      · exact of_decide_eq_true
      · exact decide_eq_true
    have h2 : zeroOn (z0 i) {0}
        ↔ (∀ l ∈ ({0} : Finset (Fin 2)), z0 i l = false) := by
      simp only [zeroOn]
    exact h1.trans h2
  have hfilter : Finset.univ.filter (fun i : Fin 3 => zeroSample z0 {0} i = true)
      = Finset.univ.filter
        (fun i : Fin 3 => ∀ l ∈ ({0} : Finset (Fin 2)), z0 i l = false) :=
    Finset.filter_congr (fun i _ => hzs i)
  have hcard : (Finset.univ.filter
      (fun i : Fin 3 => ∀ l ∈ ({0} : Finset (Fin 2)), z0 i l = false)).card
      = 2 := by decide
  have hunfold : zeroCount z0 {0}
      = (Finset.univ.filter
        (fun i : Fin 3 => zeroSample z0 {0} i = true)).card := rfl
  rw [hunfold, hfilter]
  exact hcard

/-- Both loci are `false` in exactly one sample. -/
private theorem count01 : zeroCount z0 {0, 1} = 1 := by
  classical
  have hzs : ∀ i : Fin 3, zeroSample z0 {0, 1} i = true
      ↔ (∀ l ∈ ({0, 1} : Finset (Fin 2)), z0 i l = false) := by
    intro i
    have h1 : zeroSample z0 {0, 1} i = true ↔ zeroOn (z0 i) {0, 1} := by
      simp only [zeroSample]
      constructor
      · exact of_decide_eq_true
      · exact decide_eq_true
    have h2 : zeroOn (z0 i) {0, 1}
        ↔ (∀ l ∈ ({0, 1} : Finset (Fin 2)), z0 i l = false) := by
      simp only [zeroOn]
    exact h1.trans h2
  have hfilter : Finset.univ.filter
      (fun i : Fin 3 => zeroSample z0 {0, 1} i = true)
      = Finset.univ.filter
        (fun i : Fin 3 => ∀ l ∈ ({0, 1} : Finset (Fin 2)), z0 i l = false) :=
    Finset.filter_congr (fun i _ => hzs i)
  have hcard : (Finset.univ.filter
      (fun i : Fin 3 => ∀ l ∈ ({0, 1} : Finset (Fin 2)),
        z0 i l = false)).card = 1 := by decide
  have hunfold : zeroCount z0 {0, 1}
      = (Finset.univ.filter
        (fun i : Fin 3 => zeroSample z0 {0, 1} i = true)).card := rfl
  rw [hunfold, hfilter]
  exact hcard

/-- The mixed haplotype is `false` exactly at locus `0`. -/
private theorem loci0 : zeroLoci y01 = {0} := by decide

/-- The mixed haplotype is `true` exactly at locus `1`. -/
private theorem loci1 : oneLoci y01 = {1} := by decide

/-- Part A: the power law on both loci. -/
example : zeroMass (collapsedLaw 1 f0) {0, 1} = zeroMass f0 {0, 1} ^ (2 * 1) :=
  (collapsedHaplotypeMLE_spec 2 3 1 (by decide) (by decide) f0 z0).1 {0, 1}

/-- Part B: the sample proportion on locus `0` equals `2 / 3`. -/
example : sampleProportion (zeroSample z0 {0}) = 2 / 3 := by
  have h := ((collapsedHaplotypeMLE_spec 2 3 1 (by decide) (by decide) f0 z0).2.1
    {0}).1
  rw [count0] at h
  rw [h]
  norm_num

/-- Part B: the proportion maximizes the Bernoulli likelihood. -/
example : IsMaxOn (bernoulliLikelihood (zeroSample z0 {0, 1}))
    (Set.Icc (0 : ℝ) 1) (sampleProportion (zeroSample z0 {0, 1})) :=
  ((collapsedHaplotypeMLE_spec 2 3 1 (by decide) (by decide) f0 z0).2.1
    {0, 1}).2

/-- Part C: the maximizer with its zero-masses, and the estimate with its
zero-moments and Möbius value. -/
example : ∃ ĝ : PMF (Haplotype 2), ∃ fhat : Haplotype 2 → ℝ,
    IsMaxOn (fun g : PMF (Haplotype 2) => ∏ i, g (z0 i)) Set.univ ĝ ∧
    zeroMass ĝ {0, 1} = 1 / 3 ∧
    zeroMass ĝ {0} = 2 / 3 ∧
    zeroMoment fhat {0} = Real.rpow (2 / 3) (1 / (2 * 1 : ℝ)) ∧
    zeroMoment fhat {0, 1} = Real.rpow (1 / 3) (1 / (2 * 1 : ℝ)) ∧
    fhat y01 = zeroMoment fhat {0} - zeroMoment fhat {0, 1} ∧
    fhat y01
      = Real.rpow (2 / 3) (1 / (2 * 1 : ℝ))
        - Real.rpow (1 / 3) (1 / (2 * 1 : ℝ)) := by
  obtain ⟨ĝ, hmax, hmass, fhat, hmoment, hformula⟩ :=
    (collapsedHaplotypeMLE_spec 2 3 1 (by decide) (by decide) f0 z0).2.2
  have hm01 : zeroMass ĝ {0, 1} = 1 / 3 := by
    have h := hmass {0, 1}
    rw [count01] at h
    rw [h]
    norm_num
  have hm0 : zeroMass ĝ {0} = 2 / 3 := by
    have h := hmass {0}
    rw [count0] at h
    rw [h]
    norm_num
  have hexp : (1 : ℝ) / (2 * ((1 : ℕ) : ℝ)) = 1 / (2 * 1 : ℝ) := by norm_num
  have hmo0 : zeroMoment fhat {0} = Real.rpow (2 / 3) (1 / (2 * 1 : ℝ)) := by
    have h := hmoment {0}
    rw [hm0, hexp] at h
    exact h
  have hmo01 :
      zeroMoment fhat {0, 1} = Real.rpow (1 / 3) (1 / (2 * 1 : ℝ)) := by
    have h := hmoment {0, 1}
    rw [hm01, hexp] at h
    exact h
  have hform : fhat y01
      = Real.rpow (2 / 3) (1 / (2 * 1 : ℝ))
        - Real.rpow (1 / 3) (1 / (2 * 1 : ℝ)) := by
    have h := hformula y01
    rw [loci0, loci1] at h
    have hcard1 : ({1} : Finset (Fin 2)).card = 1 :=
      Finset.card_singleton 1
    rw [hcard1, Finset.Icc_self, Finset.sum_singleton] at h
    have hpc : ({1} : Finset (Fin 2)).powersetCard 1 = {{1}} := by decide
    rw [hpc, Finset.sum_singleton] at h
    have hunion : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
    rw [hunion, count0, count01] at h
    rw [pow_one] at h
    ring_nf at h ⊢
    exact h
  have hsum : fhat y01 = zeroMoment fhat {0} - zeroMoment fhat {0, 1} := by
    rw [hform, hmo0, hmo01]
  exact ⟨ĝ, fhat, hmax, hm01, hm0, hmo0, hmo01, hsum, hform⟩

end DomainsTest.Biology.CollapsedHaplotypeMLE
