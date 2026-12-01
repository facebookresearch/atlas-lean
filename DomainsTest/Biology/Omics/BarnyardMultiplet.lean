/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BarnyardMultiplet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal unitInterval
open Domains.Biology.Omics.BarnyardMultiplet

/-! ### The estimator -/

-- An equal mixture with 0.8% mixed barcodes estimates a multiplet rate of 1.6%.
example : barnyardEstimator (1 / 2) (8 / 1000) = 16 / 1000 := by
  rw [barnyardEstimator_one_half]
  norm_num

-- For `p = 1 / 4`, a doublet is mixed with probability `2 · (1 / 4) · (3 / 4) = 3 / 8`.
example : barnyardEstimator (1 / 4) (3 / 80) = 1 / 10 := by
  norm_num [barnyardEstimator]

-- With one species only, `2p(1 - p) = 0`, and the estimate is `0` by `x / 0 = 0`.
example (x : ℝ) : barnyardEstimator 0 x = 0 := by
  simp [barnyardEstimator]

example (x : ℝ) : barnyardEstimator 1 x = 0 := by
  simp [barnyardEstimator]

/-! ### Poisson loading -/

-- At a mean of one cell per partition, `m(1) = 1 - 1 / (e - 1) ≈ 0.418`.
example : 0.418 < Po(1)[|Ici 1].real (Ici 2) ∧ Po(1)[|Ici 1].real (Ici 2) < 0.419 := by
  rw [multiplet_fraction_poisson one_pos, NNReal.coe_one]
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h3 : (0 : ℝ) < exp 1 - 1 := by linarith
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ h3]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ h3]
    nlinarith

-- A loading of one cell per partition gives more multiplets than half a cell per partition.
example : Po(1 / 2)[|Ici 1].real (Ici 2) < Po(1)[|Ici 1].real (Ici 2) :=
  strictMonoOn_multiplet_fraction_poisson (show (0 : ℝ≥0) < 1 / 2 by norm_num)
    (show (0 : ℝ≥0) < 1 by norm_num) (by norm_num)

/-! ### Mixed partitions -/

-- A single cell is never mixed.
example (p : I) :
    setBer(Iio 1, p).real {S | (∃ i < 1, i ∈ S) ∧ ∃ i < 1, i ∉ S} = 0 := by
  rw [setBernoulli_real_mixed p one_ne_zero]
  ring

-- A doublet is mixed with probability `2p(1 - p)`.
example (p : I) :
    setBer(Iio 2, p).real {S | (∃ i < 2, i ∈ S) ∧ ∃ i < 2, i ∉ S} = 2 * p * (1 - p) := by
  rw [setBernoulli_real_mixed p two_ne_zero]
  ring

-- In an equal mixture, a triplet is mixed with probability `1 - 1 / 8 - 1 / 8 = 3 / 4`, more
-- than the `1 / 2` of a doublet.
example : setBer(Iio 3, (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
    {S | (∃ i < 3, i ∈ S) ∧ ∃ i < 3, i ∉ S} = 3 / 4 := by
  rw [setBernoulli_real_mixed _ three_ne_zero]
  norm_num

example : 2 * (1 / 2 : ℝ) * (1 - 1 / 2) < 1 - (1 / 2) ^ 3 - (1 - 1 / 2) ^ 3 :=
  doublet_mixing_lt (by norm_num) (by norm_num) le_rfl

-- The bound `2p(1 - p) ≤ h_j(p)` holds at the ends `p = 0` and `p = 1`, where both sides vanish
-- for `j ≥ 1`.
example (j : ℕ) (hj : 2 ≤ j) : 2 * (0 : ℝ) * (1 - 0) ≤ 1 - 0 ^ j - (1 - 0) ^ j :=
  (doublet_mixing_le le_rfl zero_le_one hj).2

example (j : ℕ) (hj : 2 ≤ j) : 2 * (1 : ℝ) * (1 - 1) ≤ 1 - 1 ^ j - (1 - 1) ^ j :=
  (doublet_mixing_le zero_le_one le_rfl hj).2

/-! ### Sums over the loading law -/

-- When every partition holds two cells, the mixed fraction attains the doublet bound.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 2 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) =
      2 * p * (1 - p) * (Measure.dirac 2 : Measure ℕ).real (Ici 2) := by
  rw [tsum_mixing_eq_iff _ hp0 hp1]
  simp

-- When every partition holds three cells, the bound is strict.
example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' j, (Measure.dirac 3 : Measure ℕ).real {j + 2} * (1 - p ^ (j + 2) - (1 - p) ^ (j + 2)) ≠
      2 * p * (1 - p) * (Measure.dirac 3 : Measure ℕ).real (Ici 2) := by
  rw [Ne, tsum_mixing_eq_iff _ hp0 hp1]
  simp

/-! ### The barcode model is satisfiable -/

private lemma dirac_two_cond : (Measure.dirac 2 : Measure ℕ)[|Ici 1] = Measure.dirac 2 := by
  rw [ProbabilityTheory.cond, restrict_dirac' measurableSet_Ici]
  simp

-- Every partition holds two cells, so the number of cells has the law `δ₂`. One barcode, on the
-- sample space `Set ℕ` of species-A sets with the law `setBer(Iio 2, p)`, has two cells and the
-- species-A set `ω`. It meets the hypotheses of `integral_mixed_fraction`, which gives
-- `E[x] = 2p(1 - p)`.
example (p : I) :
    ∫ ω, ({_k : Fin 1 | (∃ i < 2, i ∈ ω) ∧ ∃ i < 2, i ∉ ω}.ncard : ℝ) / (1 : ℕ) ∂setBer(Iio 2, p) =
      2 * p * (1 - p) := by
  have hN : ∀ k : Fin 1, HasLaw ((fun (_ : Fin 1) (_ : Set ℕ) => (2 : ℕ)) k)
      ((Measure.dirac 2 : Measure ℕ)[|Ici 1]) setBer(Iio 2, p) := fun _ => by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [dirac_two_cond, Measure.map_const]
    simp
  have hA : ∀ (k : Fin 1) (j : ℕ),
      setBer(Iio 2, p) ((fun (_ : Fin 1) (_ : Set ℕ) => (2 : ℕ)) k ⁻¹' {j}) ≠ 0 →
      IsSetBernoulli ((fun (_ : Fin 1) (ω : Set ℕ) => ω) k) (Iio j) p
        (setBer(Iio 2, p)[|(fun (_ : Fin 1) (_ : Set ℕ) => (2 : ℕ)) k ← j]) := by
    intro k j hj
    by_cases h : j = 2
    · subst h
      have hu : (fun (_ : Set ℕ) => (2 : ℕ)) ⁻¹' {2} = univ := by
        ext
        simp
      rw [hu, cond_univ]
      exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
    · refine absurd ?_ hj
      have he : (fun (_ : Set ℕ) => (2 : ℕ)) ⁻¹' {j} = ∅ := by
        ext
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        omega
      rw [he, measure_empty]
  have key := integral_mixed_fraction (Ω := Set ℕ) (P := setBer(Iio 2, p))
    (N := fun _ _ => 2) (A := fun _ ω => ω) one_ne_zero (fun _ => measurable_const)
    (fun _ => measurable_id) hN hA
  rw [key, dirac_two_cond, tsum_eq_single 0]
  · simp
    ring
  · intro j hj
    simp [Measure.real, Measure.dirac_apply', hj]

-- Poisson loading: the number of cells has the law `Po(r)` with `r > 0`. One barcode, on the sample
-- space `ℕ × Set ℕ` with the law `Po(r)[|Ici 1] ⊗ₘ κ`, where `κ j = setBer(Iio j, p)`, has the
-- coordinates of `ω` as its number of cells and its species-A set. It meets the hypotheses of
-- `lt_integral_barnyardEstimator_of_poisson`.
private noncomputable def speciesKernel (p : I) : Kernel ℕ (Set ℕ) :=
  Kernel.ofFunOfCountable fun j => setBer(Iio j, p)

private instance (p : I) : IsMarkovKernel (speciesKernel p) :=
  ⟨fun j => by
    change IsProbabilityMeasure setBer(Iio j, p)
    infer_instance⟩

private lemma map_snd_cond (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : I) (j : ℕ)
    (hj : (μ ⊗ₘ speciesKernel p) (Prod.fst ⁻¹' {j}) ≠ 0) :
    ((μ ⊗ₘ speciesKernel p)[|Prod.fst ⁻¹' {j}]).map Prod.snd = setBer(Iio j, p) := by
  have hfst : (Prod.fst ⁻¹' {j} : Set (ℕ × Set ℕ)) = ({j} : Set ℕ) ×ˢ (univ : Set (Set ℕ)) := by
    ext ⟨a, b⟩
    simp
  ext T hT
  rw [Measure.map_apply measurable_snd hT, cond_apply (measurable_fst (measurableSet_singleton j))]
  have hinter : (Prod.fst ⁻¹' {j} ∩ Prod.snd ⁻¹' T : Set (ℕ × Set ℕ)) = ({j} : Set ℕ) ×ˢ T := by
    ext ⟨a, b⟩
    simp
  rw [hinter, Measure.compProd_apply_prod (measurableSet_singleton j) hT, hfst,
    Measure.compProd_apply_prod (measurableSet_singleton j) MeasurableSet.univ,
    lintegral_singleton, lintegral_singleton]
  rw [hfst, Measure.compProd_apply_prod (measurableSet_singleton j) MeasurableSet.univ,
    lintegral_singleton] at hj
  have hu : (speciesKernel p j) univ = 1 := measure_univ
  rw [hu, one_mul] at hj ⊢
  rw [mul_comm ((speciesKernel p j) T), ← mul_assoc, ENNReal.inv_mul_cancel hj (measure_ne_top _ _),
    one_mul]
  rfl

example (r : ℝ≥0) (hr : 0 < r) (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    1 - (r : ℝ) / (exp r - 1) <
      ∫ ω, barnyardEstimator p
        (({_k : Fin 1 | (∃ i < ω.1, i ∈ ω.2) ∧ ∃ i < ω.1, i ∉ ω.2}.ncard : ℝ) / (1 : ℕ))
        ∂(Po(r)[|Ici 1] ⊗ₘ speciesKernel p) := by
  have hcond : IsProbabilityMeasure Po(r)[|Ici 1] := by
    refine cond_isProbabilityMeasure (ne_of_gt (lt_of_lt_of_le ?_
      (measure_mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl)))))
    rw [poissonMeasure_singleton]
    exact ENNReal.ofReal_pos.2 (by positivity)
  exact (lt_integral_barnyardEstimator_of_poisson hr hp0 hp1 one_ne_zero
    (N := fun _ => Prod.fst) (A := fun _ => Prod.snd) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩)
    (fun _ j hj => ⟨measurable_snd.aemeasurable, map_snd_cond _ p j hj⟩)).2
