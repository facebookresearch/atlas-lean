/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.ThetaIndep
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Concentration

/-!
# Hoeffding's lemma for finite laws

For a statistic with values in `[-1, 1]` under a law on a finite set,
`E[e^{λ f}] ≤ e^{λ E[f] + λ²/2}` (Hoeffding's lemma, from Mathlib's sub-Gaussian bound for
bounded variables).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution MeasureTheory ProbabilityTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/- **Hoeffding's lemma** for a law on a finite set and a statistic with values in `[-1, 1]`. -/
theorem pmfExp_exp_le (p : PMF α) (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (-1 : ℝ) 1) (l : ℝ) :
    pmfExp p (fun a => Real.exp (l * f a)) ≤ Real.exp (l * pmfExp p f + l ^ 2 / 2) := by
  have hm : AEMeasurable f p.toMeasure := (measurable_of_finite f).aemeasurable
  have hb : ∀ᵐ a ∂p.toMeasure, f a ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all _ hf
  have H := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le l
  have hint : p.toMeasure[f] = pmfExp p f := integral_toMeasure_eq_pmfExp p f
  rw [hint] at H
  have hc : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) = 1 := by
    norm_num [show ‖(2 : ℝ)‖₊ = 2 from by simp]
  rw [hc] at H
  simp only [NNReal.coe_one, one_mul] at H
  have hmgf : mgf (fun a => f a - pmfExp p f) p.toMeasure l =
      pmfExp p (fun a => Real.exp (l * f a)) * Real.exp (-(l * pmfExp p f)) := by
    rw [mgf, integral_toMeasure_eq_pmfExp]
    simp only [pmfExp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [hmgf] at H
  have hpos := Real.exp_pos (-(l * pmfExp p f))
  calc pmfExp p (fun a => Real.exp (l * f a))
      = pmfExp p (fun a => Real.exp (l * f a)) * Real.exp (-(l * pmfExp p f)) *
          Real.exp (l * pmfExp p f) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (l ^ 2 / 2) * Real.exp (l * pmfExp p f) :=
        mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
    _ = Real.exp (l * pmfExp p f + l ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
