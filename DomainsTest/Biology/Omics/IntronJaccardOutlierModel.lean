/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.IntronJaccardOutlierModel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Regressions for the intron Jaccard index and the FRASER 2.0 outlier model -/

set_option autoImplicit false

namespace DomainsTest.Biology.IntronJaccard

open Finset WantedExt.Biology.IntronJaccardWanted Domains.Biology.Omics.IntronJaccard

/-- One sample around the intron `(10, 20)`. Three split reads map to it, one to the alternative
acceptor `(10, 15)`, one to the alternative donor `(5, 20)` and one to the unrelated `(30, 40)`.
One non-split read spans the boundary at `10`, one spans both boundaries `10` and `20` of the
short intron, and one spans `30`. -/
private def sample : AlignedReads ℕ (Fin 6) (Fin 3) where
  split := univ
  intron := ![(10, 20), (10, 20), (10, 20), (10, 15), (5, 20), (30, 40)]
  nonSplit := univ
  spans := ![{10}, {10, 20}, {30}]

private def introns : Finset (ℕ × ℕ) := {(10, 20), (10, 15), (5, 20), (30, 40)}

/-- A sample with no reads at all: both observation sets are empty. -/
private def emptySample : AlignedReads ℕ (Fin 1) (Fin 1) where
  split := ∅
  intron := fun _ => (0, 1)
  nonSplit := ∅
  spans := fun _ => ∅

private noncomputable def myFitted : FittedAutoencoder 1 1 where
  encoder := fun _ _ => 0
  decoder := fun _ _ => ⟨1 / 2, by norm_num⟩
  dispersion := fun _ => ⟨1 / 2, by norm_num⟩

private def genes1 : Fin 1 → Finset (Fin 1) := fun _ => {0}

private theorem hgenes1 : ∀ a, (genes1 a).Nonempty := fun _ => ⟨0, by simp [genes1]⟩

private def samples1 : Fin 1 → AlignedReads ℕ (Fin 6) (Fin 3) := fun _ => sample

private def introns1 : Fin 1 → ℕ × ℕ := fun _ => (10, 20)

private theorem hj1 : ∀ j, (introns1 j).1 ≠ (introns1 j).2 := by decide

private theorem hI1 : ∀ i r, r ∈ (samples1 i).split → (samples1 i).intron r ∈ introns := by
  decide

private def samples1e : Fin 1 → AlignedReads ℕ (Fin 1) (Fin 1) := fun _ => emptySample

private def introns1e : Fin 1 → ℕ × ℕ := fun _ => (0, 1)

private theorem hj1e : ∀ j, (introns1e j).1 ≠ (introns1e j).2 := by decide

private theorem hI1e :
    ∀ i r, r ∈ (samples1e i).split → (samples1e i).intron r ∈ (∅ : Finset (ℕ × ℕ)) := by
  decide

private noncomputable def fit1 : (Fin 1 → Fin 1 → ℝ) → FittedAutoencoder 1 1 :=
  fun _ => myFitted

private noncomputable def testInput : Fin 1 → Fin 1 → ℝ := fun _ _ =>
  let z := smoothedRatio (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card
    (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card 1
  Real.log (z / (1 - z))

private noncomputable def P01 : Fin 1 → Fin 1 → ℝ := fun a b =>
  (myFitted.decoder (myFitted.encoder (testInput a)) b).val

private noncomputable def R01 : Fin 1 → ℝ := fun b => (myFitted.dispersion b).val

private noncomputable def law01 : Fin 1 → Fin 1 → ℕ → ℝ := fun a b =>
  ProbabilityTheory.betaBinomialPMF
    (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card
    (P01 a b * ((1 - R01 b) / R01 b)) ((1 - P01 a b) * ((1 - R01 b) / R01 b))

private noncomputable def p01 : Fin 1 → Fin 1 → ℝ := fun a b =>
  twoSidedCountPValue (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card
    (law01 a b) (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card

private noncomputable def geneP01 : Fin 1 → ℝ := fun a =>
  genePValue (genes1 a) (hgenes1 a) (p01 0)

-- The common units are the junction observations of `(10, 20)`.
example : sample.donorObservations 10 ∩ sample.acceptorObservations 20 =
    {r ∈ sample.split | sample.intron r = (10, 20)}.map Function.Embedding.inl := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.1

-- A non-split read spanning both boundaries supplies two distinct units.
example : ∀ r ∈ sample.nonSplit, (10 : ℕ) ∈ sample.spans r → (20 : ℕ) ∈ sample.spans r →
    Sum.inr (r, 10) ∈ sample.donorObservations 10 ∧
    Sum.inr (r, 20) ∈ sample.acceptorObservations 20 ∧
      (Sum.inr (r, 10) : Fin 6 ⊕ Fin 3 × ℕ) ≠ Sum.inr (r, 20) := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.1

example : Sum.inr (1, 10) ∈ sample.donorObservations 10 ∧
    Sum.inr (1, 20) ∈ sample.acceptorObservations 20 ∧
      (Sum.inr (1, 10) : Fin 6 ⊕ Fin 3 × ℕ) ≠ Sum.inr (1, 20) := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h2 : ∀ r ∈ sample.nonSplit, (10 : ℕ) ∈ sample.spans r → (20 : ℕ) ∈ sample.spans r →
      Sum.inr (r, 10) ∈ sample.donorObservations 10 ∧
      Sum.inr (r, 20) ∈ sample.acceptorObservations 20 ∧
        (Sum.inr (r, 10) : Fin 6 ⊕ Fin 3 × ℕ) ≠ Sum.inr (r, 20) := h.2.1
  exact h2 1 (by decide) (by decide) (by decide)

-- The numerator counts the three junction observations of `(10, 20)`.
example : (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card = 3 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h3 : (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card =
      #{r ∈ sample.split | sample.intron r = (10, 20)} := h.2.2.1
  rw [h3]
  decide

-- The union has `4 + 4 + (2 + 1) - 3 = 8` units.
example : (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card = 8 := by
  decide

-- The denominator in closed form: donor, acceptor and boundary counts.
example : ((sample.donorObservations 10 ∪ sample.acceptorObservations 20).card : ℝ) =
    ∑ K ∈ introns with K.1 = 10, (#{r ∈ sample.split | sample.intron r = K} : ℝ) +
    ∑ K ∈ introns with K.2 = 20, (#{r ∈ sample.split | sample.intron r = K} : ℝ) +
    ∑ t ∈ {(10 : ℕ), 20}, (#{r ∈ sample.nonSplit | t ∈ sample.spans r} : ℝ) -
    #{r ∈ sample.split | sample.intron r = (10, 20)} := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.2.2.1

-- The union is nonempty exactly when some read gives evidence at `10` or `20`.
example : 0 < (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card ↔
    (∃ r ∈ sample.split, (sample.intron r).1 = 10 ∨ (sample.intron r).2 = 20) ∨
      ∃ r ∈ sample.nonSplit, (10 : ℕ) ∈ sample.spans r ∨ (20 : ℕ) ∈ sample.spans r := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.2.2.2.1

example : (∃ r ∈ sample.split, (sample.intron r).1 = 10 ∨ (sample.intron r).2 = 20) ∨
    ∃ r ∈ sample.nonSplit, (10 : ℕ) ∈ sample.spans r ∨ (20 : ℕ) ∈ sample.spans r := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h5 : 0 < (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card ↔
      (∃ r ∈ sample.split, (sample.intron r).1 = 10 ∨ (sample.intron r).2 = 20) ∨
        ∃ r ∈ sample.nonSplit, (10 : ℕ) ∈ sample.spans r ∨ (20 : ℕ) ∈ sample.spans r :=
    h.2.2.2.2.1
  exact h5.mp (by decide)

-- The raw index is undefined exactly for empty unions.
example : (rawIntronJaccard sample (10, 20) = none) ↔
    (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card = 0 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.2.2.2.2.1

-- On evidence the raw index is `3 / 8`.
example : rawIntronJaccard sample (10, 20) = some (3 / 8) := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h7 : 0 < (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card →
      rawIntronJaccard sample (10, 20) = some
        (((sample.donorObservations 10 ∩ sample.acceptorObservations 20).card : ℝ) /
          ((sample.donorObservations 10 ∪ sample.acceptorObservations 20).card : ℝ)) :=
    fun hn => (h.2.2.2.2.2.2.1 hn).1
  have hraw := h7 (by decide)
  rw [show (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card = 3 from by
    decide] at hraw
  rw [show (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card = 8 from by
    decide] at hraw
  simpa using hraw

-- The closed form gives the same value, `3 / 8`.
example : sample.intronJaccard (10, 20) = 3 / 8 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h7 : 0 < (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card →
      sample.intronJaccard (10, 20) = (#{r ∈ sample.split | sample.intron r = (10, 20)} : ℝ) /
        (∑ K ∈ introns with K.1 = 10, (#{r ∈ sample.split | sample.intron r = K} : ℝ) +
        ∑ K ∈ introns with K.2 = 20, (#{r ∈ sample.split | sample.intron r = K} : ℝ) +
        ∑ t ∈ {(10 : ℕ), 20}, (#{r ∈ sample.nonSplit | t ∈ sample.spans r} : ℝ) -
        #{r ∈ sample.split | sample.intron r = (10, 20)}) :=
    fun hn => (h.2.2.2.2.2.2.1 hn).2.1
  have heq := h7 (by decide)
  have hnum : #{r ∈ sample.split | sample.intron r = (10, 20)} = 3 := by decide
  have hsumL : ∑ K ∈ introns with K.1 = 10, (#{r ∈ sample.split | sample.intron r = K} : ℝ) =
      4 := by
    have h : ∑ K ∈ introns with K.1 = 10, #{r ∈ sample.split | sample.intron r = K} = 4 := by
      decide
    exact_mod_cast h
  have hsumR : ∑ K ∈ introns with K.2 = 20, (#{r ∈ sample.split | sample.intron r = K} : ℝ) =
      4 := by
    have h : ∑ K ∈ introns with K.2 = 20, #{r ∈ sample.split | sample.intron r = K} = 4 := by
      decide
    exact_mod_cast h
  have hsumB : ∑ t ∈ {(10 : ℕ), 20}, (#{r ∈ sample.nonSplit | t ∈ sample.spans r} : ℝ) = 3 := by
    have h : ∑ t ∈ {(10 : ℕ), 20}, #{r ∈ sample.nonSplit | t ∈ sample.spans r} = 3 := by decide
    exact_mod_cast h
  rw [hnum, hsumL, hsumR, hsumB] at heq
  norm_num at heq
  exact heq

-- The index lies in `[0, 1]`.
example : sample.intronJaccard (10, 20) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h7 : 0 < (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card →
      sample.intronJaccard (10, 20) ∈ Set.Icc (0 : ℝ) 1 :=
    fun hn => (h.2.2.2.2.2.2.1 hn).2.2
  exact h7 (by decide)

-- Smoothing `(3 + 1) / (8 + 2)` with pseudocount `1` lands in `(0, 1)`.
example : smoothedRatio 3 8 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  have h8 : 0 < ((sample.donorObservations 10 ∪ sample.acceptorObservations 20).card : ℝ) +
      2 * 1 ∧ smoothedRatio (sample.donorObservations 10 ∩
        sample.acceptorObservations 20).card
        (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card 1 ∈
      Set.Ioo (0 : ℝ) 1 := h.2.2.2.2.2.2.2.1
  rw [show (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card = 3 from by
    decide] at h8
  rw [show (sample.donorObservations 10 ∪ sample.acceptorObservations 20).card = 8 from by
    decide] at h8
  exact h8.2

-- The conditional mean is trials times fitted proportion.
example : ∑ t ∈ range ((sample.donorObservations 10 ∪ sample.acceptorObservations 20).card + 1),
    (t : ℝ) * law01 0 0 t =
    ((sample.donorObservations 10 ∪ sample.acceptorObservations 20).card : ℝ) * P01 0 0 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.2.2.2.2.2.2.2.2.1

-- At level `q ∈ [0, 1]`, the gene is rejected exactly at a qualifying step-up rank.
example : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin 1,
    a ∈ fraser2Rejections genes1 hgenes1 p01 q 0 ↔
      ∃ r ∈ Icc (1 : ℕ) 1,
        r ≤ #{b : Fin 1 | geneP01 b ≤ (q / harmonic 1) * (r : ℝ) / ((1 : ℕ) : ℝ)} ∧
        geneP01 a ≤ (q / harmonic 1) * (r : ℝ) / ((1 : ℕ) : ℝ) := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1 introns1 hj1
    introns hI1 genes1 hgenes1 1 one_pos fit1 0 0
  exact h.2.2.2.2.2.2.2.2.2.2

-- With no reads, the raw index is undefined.
example : rawIntronJaccard emptySample (0, 1) = none := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1e introns1e hj1e
    (∅ : Finset (ℕ × ℕ)) hI1e genes1 hgenes1 1 one_pos fit1 0 0
  have h6 : (rawIntronJaccard emptySample (0, 1) = none) ↔
      (emptySample.donorObservations 0 ∪ emptySample.acceptorObservations 1).card = 0 :=
    h.2.2.2.2.2.1
  exact h6.mpr (by decide)

-- With no evidence, smoothing with pseudocount `1` gives `1 / 2`.
example : smoothedRatio 0 0 1 = 1 / 2 := by
  have h := intronJaccard_spec (s := 1) (m := 1) (g := 1) (latent := 1) samples1e introns1e hj1e
    (∅ : Finset (ℕ × ℕ)) hI1e genes1 hgenes1 1 one_pos fit1 0 0
  have h9 : (emptySample.donorObservations 0 ∪ emptySample.acceptorObservations 1).card = 0 →
      smoothedRatio (emptySample.donorObservations 0 ∩ emptySample.acceptorObservations 1).card
        (emptySample.donorObservations 0 ∪ emptySample.acceptorObservations 1).card 1 =
        1 / 2 := h.2.2.2.2.2.2.2.2.1
  have h10 := h9 (by decide)
  rw [show (emptySample.donorObservations 0 ∩ emptySample.acceptorObservations 1).card = 0 from
    by decide] at h10
  rw [show (emptySample.donorObservations 0 ∪ emptySample.acceptorObservations 1).card = 0 from
    by decide] at h10
  exact h10

-- Three genes over four introns; the first gene holds two introns with tied p-values.
private def genes3 : Fin 3 → Finset (Fin 4) := ![{0, 1}, {2}, {3}]

private theorem hgenes3 : ∀ a, (genes3 a).Nonempty := by
  intro a
  have hall : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases hall a with rfl | rfl | rfl
  · exact ⟨0, by simp [genes3]⟩
  · exact ⟨2, by simp [genes3]⟩
  · exact ⟨3, by simp [genes3]⟩

-- Explicit intron p-values with a tie in the first gene.
private def p30 : Fin 4 → ℝ := ![0.005, 0.005, 0.01, 0.5]

private def p3 : Fin 1 → Fin 4 → ℝ := fun _ => p30

private noncomputable def geneP3 : Fin 3 → ℝ := fun a => genePValue (genes3 a) (hgenes3 a) (p3 0)

private theorem hp30_0 : p30 0 = (0.005 : ℝ) := rfl

private theorem hp30_1 : p30 1 = (0.005 : ℝ) := by simp [p30]

private theorem hp30_2 : p30 2 = (0.01 : ℝ) := by simp [p30]

private theorem hp30_3 : p30 3 = (0.5 : ℝ) := by simp [p30]

private theorem hg30 : genes3 0 = ({0, 1} : Finset (Fin 4)) := rfl

private theorem hg31 : genes3 1 = ({2} : Finset (Fin 4)) := by simp [genes3]

private theorem hg32 : genes3 2 = ({3} : Finset (Fin 4)) := by simp [genes3]

private theorem hcard0 : (genes3 0).card = 2 := by simp [genes3]

private theorem hcard1 : (genes3 1).card = 1 := by simp [genes3]

private theorem hcard2 : (genes3 2).card = 1 := by simp [genes3]

-- No intron p-value is strictly below the tied value `0.005`.
private theorem filt0 : ((genes3 0).filter fun t => p30 t < p30 0).card = 0 := by
  have h : ((genes3 0).filter fun t => p30 t < p30 0) = ∅ := by
    ext x
    simp [hg30]
    intro hx
    rcases hx with rfl | rfl
    · simp [hp30_0]
    · simp [hp30_1, hp30_0]
  rw [h, Finset.card_empty]

private theorem filt1 : ((genes3 0).filter fun t => p30 t < p30 1).card = 0 := by
  have h : ((genes3 0).filter fun t => p30 t < p30 1) = ∅ := by
    ext x
    simp [hg30]
    intro hx
    rcases hx with rfl | rfl
    · simp [hp30_0, hp30_1]
    · simp [hp30_1]
  rw [h, Finset.card_empty]

private theorem filt2 : ((genes3 1).filter fun t => p30 t < p30 2).card = 0 := by
  have h : ((genes3 1).filter fun t => p30 t < p30 2) = ∅ := by
    ext x
    simp [hg31]
    intro hx
    rcases hx with rfl
    simp [hp30_2]
  rw [h, Finset.card_empty]

private theorem filt3 : ((genes3 2).filter fun t => p30 t < p30 3).card = 0 := by
  have h : ((genes3 2).filter fun t => p30 t < p30 3) = ∅ := by
    ext x
    simp [hg32]
    intro hx
    rcases hx with rfl
    simp [hp30_3]
  rw [h, Finset.card_empty]

-- Holm values on the tied gene use multiplier `2`; the tie counts no strictly smaller value.
private theorem holm00 : holmAdjusted (genes3 0) (hgenes3 0) p30 0 = 0.01 := by
  unfold holmAdjusted
  have t0 : (if p30 0 ≤ p30 0 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 0).card : ℕ) : ℝ) * p30 0 else 0) = 0.01 := by
    have hle : p30 0 ≤ p30 0 := le_refl _
    simp only [hle, ↓reduceIte]
    rw [filt0, hcard0, hp30_0]
    norm_num
  have t1 : (if p30 1 ≤ p30 0 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 1).card : ℕ) : ℝ) * p30 1 else 0) = 0.01 := by
    have hle : p30 1 ≤ p30 0 := by simp [hp30_0, hp30_1]
    simp only [hle, ↓reduceIte]
    rw [filt1, hcard0, hp30_1]
    norm_num
  have hmax : ((genes3 0).image fun l => if p30 l ≤ p30 0 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 l).card : ℕ) : ℝ) * p30 l else 0).max' ((genes3 0).image_nonempty.mpr (hgenes3 0)) = 0.01 := by
    rw [Finset.max'_eq_iff]
    constructor
    · simp only [Finset.mem_image]
      exact ⟨0, by simp [hg30], t0⟩
    · intro b hb
      simp only [Finset.mem_image] at hb
      rcases hb with ⟨l, hl, rfl⟩
      simp [hg30] at hl
      rcases hl with rfl | rfl
      · rw [t0]
      · rw [t1]
  rw [hmax]
  norm_num

private theorem holm01 : holmAdjusted (genes3 0) (hgenes3 0) p30 1 = 0.01 := by
  unfold holmAdjusted
  have t0 : (if p30 0 ≤ p30 1 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 0).card : ℕ) : ℝ) * p30 0 else 0) = 0.01 := by
    have hle : p30 0 ≤ p30 1 := by simp [hp30_0, hp30_1]
    simp only [hle, ↓reduceIte]
    rw [filt0, hcard0, hp30_0]
    norm_num
  have t1 : (if p30 1 ≤ p30 1 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 1).card : ℕ) : ℝ) * p30 1 else 0) = 0.01 := by
    have hle : p30 1 ≤ p30 1 := le_refl _
    simp only [hle, ↓reduceIte]
    rw [filt1, hcard0, hp30_1]
    norm_num
  have hmax : ((genes3 0).image fun l => if p30 l ≤ p30 1 then (((genes3 0).card - ((genes3 0).filter fun t => p30 t < p30 l).card : ℕ) : ℝ) * p30 l else 0).max' ((genes3 0).image_nonempty.mpr (hgenes3 0)) = 0.01 := by
    rw [Finset.max'_eq_iff]
    constructor
    · simp only [Finset.mem_image]
      exact ⟨1, by simp [hg30], t1⟩
    · intro b hb
      simp only [Finset.mem_image] at hb
      rcases hb with ⟨l, hl, rfl⟩
      simp [hg30] at hl
      rcases hl with rfl | rfl
      · rw [t0]
      · rw [t1]
  rw [hmax]
  norm_num

-- Single-intron genes keep multiplier `1`.
private theorem holm12 : holmAdjusted (genes3 1) (hgenes3 1) p30 2 = 0.01 := by
  unfold holmAdjusted
  have t2 : (if p30 2 ≤ p30 2 then (((genes3 1).card - ((genes3 1).filter fun t => p30 t < p30 2).card : ℕ) : ℝ) * p30 2 else 0) = 0.01 := by
    have hle : p30 2 ≤ p30 2 := le_refl _
    simp only [hle, ↓reduceIte]
    rw [filt2, hcard1, hp30_2]
    norm_num
  have hmax : ((genes3 1).image fun l => if p30 l ≤ p30 2 then (((genes3 1).card - ((genes3 1).filter fun t => p30 t < p30 l).card : ℕ) : ℝ) * p30 l else 0).max' ((genes3 1).image_nonempty.mpr (hgenes3 1)) = 0.01 := by
    rw [Finset.max'_eq_iff]
    constructor
    · simp only [Finset.mem_image]
      exact ⟨2, by simp [hg31], t2⟩
    · intro b hb
      simp only [Finset.mem_image] at hb
      rcases hb with ⟨l, hl, rfl⟩
      simp [hg31] at hl
      rcases hl with rfl
      rw [t2]
  rw [hmax]
  norm_num

private theorem holm23 : holmAdjusted (genes3 2) (hgenes3 2) p30 3 = 0.5 := by
  unfold holmAdjusted
  have t3 : (if p30 3 ≤ p30 3 then (((genes3 2).card - ((genes3 2).filter fun t => p30 t < p30 3).card : ℕ) : ℝ) * p30 3 else 0) = 0.5 := by
    have hle : p30 3 ≤ p30 3 := le_refl _
    simp only [hle, ↓reduceIte]
    rw [filt3, hcard2, hp30_3]
    norm_num
  have hmax : ((genes3 2).image fun l => if p30 l ≤ p30 3 then (((genes3 2).card - ((genes3 2).filter fun t => p30 t < p30 l).card : ℕ) : ℝ) * p30 l else 0).max' ((genes3 2).image_nonempty.mpr (hgenes3 2)) = 0.5 := by
    rw [Finset.max'_eq_iff]
    constructor
    · simp only [Finset.mem_image]
      exact ⟨3, by simp [hg32], t3⟩
    · intro b hb
      simp only [Finset.mem_image] at hb
      rcases hb with ⟨l, hl, rfl⟩
      simp [hg32] at hl
      rcases hl with rfl
      rw [t3]
  rw [hmax]
  norm_num

-- Gene p-values are minima of the Holm-adjusted values.
private theorem geneP0_eq : genePValue (genes3 0) (hgenes3 0) p30 = 0.01 := by
  unfold genePValue
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_image]
    exact ⟨0, by simp [hg30], holm00⟩
  · intro b hb
    simp only [Finset.mem_image] at hb
    rcases hb with ⟨l, hl, rfl⟩
    simp [hg30] at hl
    rcases hl with rfl | rfl
    · rw [holm00]
    · rw [holm01]

private theorem geneP1_eq : genePValue (genes3 1) (hgenes3 1) p30 = 0.01 := by
  unfold genePValue
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_image]
    exact ⟨2, by simp [hg31], holm12⟩
  · intro b hb
    simp only [Finset.mem_image] at hb
    rcases hb with ⟨l, hl, rfl⟩
    simp [hg31] at hl
    rcases hl with rfl
    rw [holm12]

private theorem geneP2_eq : genePValue (genes3 2) (hgenes3 2) p30 = 0.5 := by
  unfold genePValue
  rw [Finset.min'_eq_iff]
  constructor
  · simp only [Finset.mem_image]
    exact ⟨3, by simp [hg32], holm23⟩
  · intro b hb
    simp only [Finset.mem_image] at hb
    rcases hb with ⟨l, hl, rfl⟩
    simp [hg32] at hl
    rcases hl with rfl
    rw [holm23]

private theorem hH3R : ((harmonic 3 : ℚ) : ℝ) = 11/6 := by norm_num [harmonic_succ, harmonic_zero]

private theorem hLev : ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) = 3/55 := by rw [hH3R]; norm_num

private theorem hLev_nonneg : (0 : ℝ) ≤ (1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ) := by rw [hLev]; norm_num

private theorem gP3_0 : geneP3 0 = (0.01 : ℝ) := geneP0_eq

private theorem gP3_1 : geneP3 1 = (0.01 : ℝ) := geneP1_eq

private theorem gP3_2 : geneP3 2 = (0.5 : ℝ) := geneP2_eq

-- At rank `r = 2` two gene p-values lie below the step-up threshold.
open MathlibExt.Probability.Statistics.MultipleTesting in
private theorem num2 : 2 ≤ numBelow geneP3 (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
  have hH : ((harmonic 3 : ℚ) : ℝ) = 11/6 := hH3R
  have hthr : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2/55 := by
    rw [hH]
    norm_num
  rw [hthr]
  unfold numBelow
  have hset : Finset.filter (fun i => geneP3 i ≤ 2/55) Finset.univ = ({0, 1} : Finset (Fin 3)) := by
    ext x
    simp [Finset.mem_filter, Finset.mem_univ]
    have hall : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases hall x with rfl | rfl | rfl
    · simp [gP3_0]
      norm_num
    · simp [gP3_1]
      norm_num
    · simp [gP3_2]
      norm_num
  rw [hset]
  norm_num

open MathlibExt.Probability.Statistics.MultipleTesting in
private theorem bh_ge2 : 2 ≤ bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 := by
  apply le_bhIndex (by norm_num) num2

private def introns4 : Fin 4 → ℕ × ℕ := ![(10, 20), (10, 15), (5, 20), (30, 40)]

private theorem hj4 : ∀ j, (introns4 j).1 ≠ (introns4 j).2 := by decide

private noncomputable def myFitted4 : FittedAutoencoder 4 1 where
  encoder := fun _ _ => 0
  decoder := fun _ _ => ⟨1 / 2, by norm_num⟩
  dispersion := fun _ => ⟨1 / 2, by norm_num⟩

private noncomputable def fit4 : (Fin 1 → Fin 4 → ℝ) → FittedAutoencoder 4 1 :=
  fun _ => myFitted4

-- Uniform beta-binomial masses with `n = 2` and `α = β = 1`.
private theorem bb0 : ProbabilityTheory.betaBinomialPMF 2 1 1 0 = 1/3 := by
  unfold ProbabilityTheory.betaBinomialPMF
  simp [ascPochhammer_succ_eval]
  norm_num

private theorem bb1 : ProbabilityTheory.betaBinomialPMF 2 1 1 1 = 1/3 := by
  unfold ProbabilityTheory.betaBinomialPMF
  simp [ascPochhammer_succ_eval]
  norm_num

private theorem bb2 : ProbabilityTheory.betaBinomialPMF 2 1 1 2 = 1/3 := by
  unfold ProbabilityTheory.betaBinomialPMF
  simp [ascPochhammer_succ_eval]
  norm_num

-- The harmonic number for three genes.
example : (harmonic 3 : ℚ) = 11/6 := by simp [harmonic_succ, harmonic_zero]; norm_num

-- The Benjamini–Yekutieli scaling exceeds one for three genes.
example : (1 : ℝ) < harmonic 3 := by norm_num [harmonic_succ, harmonic_zero]

-- At level `1/10` the first gene is rejected via the step-up rank `r = 2`.
open MathlibExt.Probability.Statistics.MultipleTesting in
example : (0 : Fin 3) ∈ fraser2Rejections genes3 hgenes3 p3 (1/10 : ℝ) 0 := by
  unfold fraser2Rejections bhRejections
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hP : (fun a => genePValue (genes3 a) (hgenes3 a) (p3 0)) = geneP3 := rfl
  have hG0 : genePValue (genes3 0) (hgenes3 0) (p3 0) = geneP3 0 := rfl
  rw [hP]
  rw [hG0, gP3_0]
  have hH : ((harmonic 3 : ℚ) : ℝ) = 11/6 := hH3R
  have hthr2 : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2/55 := by
    rw [hH]
    norm_num
  have h01 : (0.01 : ℝ) ≤ 2/55 := by norm_num
  have hmono : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ≤ (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * (bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 : ℝ) / ((3 : ℕ) : ℝ)) := by
    have h2le : ((2 : ℕ) : ℝ) ≤ (bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 : ℝ) := by
      exact_mod_cast bh_ge2
    have hpos : (0 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
    rw [div_le_div_iff_of_pos_right hpos]
    exact mul_le_mul_of_nonneg_left h2le hLev_nonneg
  rw [← hthr2] at h01
  exact le_trans h01 hmono

-- At level `1/10` the third gene is not rejected.
open MathlibExt.Probability.Statistics.MultipleTesting in
example : (2 : Fin 3) ∉ fraser2Rejections genes3 hgenes3 p3 (1/10 : ℝ) 0 := by
  unfold fraser2Rejections bhRejections
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hmem
  have hP : (fun a => genePValue (genes3 a) (hgenes3 a) (p3 0)) = geneP3 := rfl
  have hG2 : genePValue (genes3 2) (hgenes3 2) (p3 0) = geneP3 2 := rfl
  rw [hP] at hmem
  rw [hG2, gP3_2] at hmem
  have hle3 : bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 ≤ 3 := bhIndex_le _ _
  have hH : ((harmonic 3 : ℚ) : ℝ) = 11/6 := hH3R
  have hthr3 : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 3/55 := by
    rw [hH]
    norm_num
  have hmono : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * (bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 : ℝ) / ((3 : ℕ) : ℝ)) ≤ 3/55 := by
    have hle : (bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 : ℝ) ≤ ((3 : ℕ) : ℝ) := by
      exact_mod_cast hle3
    have hpos : (0 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
    have h1 : (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * (bhIndex ((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) geneP3 : ℝ) / ((3 : ℕ) : ℝ)) ≤ (((1/10 : ℝ) / ((harmonic 3 : ℚ) : ℝ)) * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
      rw [div_le_div_iff_of_pos_right hpos]
      exact mul_le_mul_of_nonneg_left hle hLev_nonneg
    rw [hthr3] at h1
    exact h1
  have hmem2 : (0.5 : ℝ) ≤ 3/55 := le_trans hmem hmono
  norm_num at hmem2

-- On the uniform mass the two-sided p-value at `k = 0` is `2/3`.
example : twoSidedCountPValue 2 (ProbabilityTheory.betaBinomialPMF 2 1 1) 0 = 2/3 := by
  unfold twoSidedCountPValue
  have hlow : (∑ t ∈ range (2 + 1) with t ≤ 0, ProbabilityTheory.betaBinomialPMF 2 1 1 t) = 1/3 := by
    have hset : Finset.filter (fun t => t ≤ 0) (Finset.range (2 + 1)) = {0} := by decide
    simp only [hset]
    simp [bb0]
  have hup : (∑ t ∈ range (2 + 1) with 0 ≤ t, ProbabilityTheory.betaBinomialPMF 2 1 1 t) = 1 := by
    have hset : Finset.filter (fun t => 0 ≤ t) (Finset.range (2 + 1)) = {0, 1, 2} := by decide
    simp only [hset]
    simp [Finset.sum_insert, Finset.sum_singleton, bb0, bb1, bb2]
    norm_num
  rw [hlow, hup]
  norm_num

-- With four introns and three genes the numerator still counts three junctions.
example : (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card = 3 := by
  have h := intronJaccard_spec (s := 1) (m := 4) (g := 3) (latent := 1) samples1 introns4 hj4
    introns hI1 genes3 hgenes3 1 one_pos fit4 0 0
  have h3 : (sample.donorObservations 10 ∩ sample.acceptorObservations 20).card =
      #{r ∈ sample.split | sample.intron r = (10, 20)} := h.2.2.1
  rw [h3]
  decide

end DomainsTest.Biology.IntronJaccard
