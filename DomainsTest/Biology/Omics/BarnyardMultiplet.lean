/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.BarnyardMultiplet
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

/-! ### The barcode model is satisfiable -/

-- On the sample space `ℕ × Set ℕ` with the law `ν ⊗ₘ κ`, where `κ = setBernoulliIioKernel p`, a
-- barcode whose number of cells and species-A set are the two coordinates meets the hypotheses
-- of the barcode theorems: its number of cells has the law `ν`, and the conditional law of its
-- species-A set given its number of cells is `κ`.
private lemma hasLaw_fst (ν : Measure ℕ) [SFinite ν] (p : I) :
    HasLaw (Prod.fst : ℕ × Set ℕ → ℕ) ν (ν ⊗ₘ setBernoulliIioKernel p) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩

private lemma hasCondDistrib_snd (ν : Measure ℕ) [SFinite ν] (p : I) :
    HasCondDistrib (Prod.snd : ℕ × Set ℕ → Set ℕ) Prod.fst (setBernoulliIioKernel p)
      (ν ⊗ₘ setBernoulliIioKernel p) where
  aemeasurable := measurable_id.aemeasurable
  map_eq := by
    rw [(hasLaw_fst ν p).map_eq]
    exact Measure.map_id

private lemma dirac_two_cond : (Measure.dirac 2 : Measure ℕ)[|Ici 1] = Measure.dirac 2 := by
  rw [ProbabilityTheory.cond, restrict_dirac' measurableSet_Ici]
  simp

-- Every partition holds two cells, so the number of cells has the law `δ₂`. One barcode then has
-- `E[x] = 2p(1 - p)`, by `integral_mixed_fraction`.
example (p : I) :
    ∫ ω, ({_k : Fin 1 | (∃ i < ω.1, i ∈ ω.2) ∧ ∃ i < ω.1, i ∉ ω.2}.ncard : ℝ) / (1 : ℕ)
      ∂(Measure.dirac 2 ⊗ₘ setBernoulliIioKernel p) = 2 * p * (1 - p) := by
  have hN : HasLaw (Prod.fst : ℕ × Set ℕ → ℕ) ((Measure.dirac 2 : Measure ℕ)[|Ici 1])
      (Measure.dirac 2 ⊗ₘ setBernoulliIioKernel p) := by
    rw [dirac_two_cond]
    exact hasLaw_fst _ p
  have key := integral_mixed_fraction (μ := Measure.dirac 2) (p := p) one_ne_zero
    (N := fun _ => Prod.fst) (A := fun _ => Prod.snd) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => hN) (fun _ => hasCondDistrib_snd _ p)
  rw [key, dirac_two_cond, tsum_eq_single 0]
  · simp
    ring
  · intro j hj
    simp [Measure.real, Measure.dirac_apply', hj]

-- Poisson loading: the number of cells has the law `Po(r)` with `r > 0`. One barcode then meets
-- the hypotheses of `lt_integral_barnyardEstimator_of_poisson`.
example (r : ℝ≥0) (hr : 0 < r) (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    1 - (r : ℝ) / (exp r - 1) <
      ∫ ω, barnyardEstimator p
        (({_k : Fin 1 | (∃ i < ω.1, i ∈ ω.2) ∧ ∃ i < ω.1, i ∉ ω.2}.ncard : ℝ) / (1 : ℕ))
        ∂(Po(r)[|Ici 1] ⊗ₘ setBernoulliIioKernel p) := by
  have hcond : IsProbabilityMeasure Po(r)[|Ici 1] := by
    refine cond_isProbabilityMeasure (ne_of_gt (lt_of_lt_of_le ?_
      (measure_mono (singleton_subset_iff.2 (mem_Ici.2 le_rfl)))))
    rw [poissonMeasure_singleton]
    exact ENNReal.ofReal_pos.2 (by positivity)
  exact (lt_integral_barnyardEstimator_of_poisson hr hp0 hp1 one_ne_zero
    (N := fun _ => Prod.fst) (A := fun _ => Prod.snd) (fun _ => measurable_fst)
    (fun _ => measurable_snd) (fun _ => hasLaw_fst _ p) (fun _ => hasCondDistrib_snd _ p)).2
