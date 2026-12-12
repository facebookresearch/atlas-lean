/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.SymmetricChannelCapacity
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-! # Information density of independent uses of a finite channel -/

@[expose] public section

namespace InformationTheory

open Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {α β : Type*} [Fintype α] [Fintype β]

-- Real representative of the base-two log-likelihood ratio; only joint-support values matter.
noncomputable def channelInformationDensity (p : PMF α) (W : α → PMF β) (z : α × β) : ℝ :=
  logb 2 (((W z.1) z.2).toReal / ((channelJoint W p).map Prod.snd z.2).toReal)

private lemma mean_density (p : PMF α) (W : α → PMF β) :
    ∑ z, ((channelJoint W p) z).toReal * channelInformationDensity p W z =
      finiteMutualInformation (channelJoint W p) := by
  let J := channelJoint W p
  have hx (z : α × β) : (J z).toReal = (p z.1).toReal * ((W z.1) z.2).toReal := by
    exact (congrArg ENNReal.toReal (channelJoint_apply W p z.1 z.2)).trans ENNReal.toReal_mul
  have hterm (z : α × β) : (J z).toReal * channelInformationDensity p W z =
      ((J z).toReal * log (J z).toReal - (J z).toReal * log ((J.map Prod.fst) z.1).toReal -
      (J z).toReal * log ((J.map Prod.snd) z.2).toReal) / log 2 := by
    by_cases hz : (J z).toReal = 0
    · simp [hz]
    have hxy := hx z
    have ha := left_ne_zero_of_mul (hxy ▸ hz)
    have hb := right_ne_zero_of_mul (hxy ▸ hz)
    have hc := ((lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)).trans_le
      (toReal_le_map_apply J Prod.snd z)).ne'
    simp only [channelInformationDensity, logb,
      log_div hb hc, hx, J, channelJoint_fst, log_mul ha hb]
    ring
  change (∑ z, (J z).toReal * _) = _
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, sum_mul_log_map]
  rw [← neg_neg (∑ z, (J z).toReal * log (J z).toReal), ← shannonEntropy_mul_log_two,
    finiteMutualInformation_eq, div_eq_iff (log_pos one_lt_two).ne']
  ring

/-- **Law of large numbers for information density.** Use a finite discrete memoryless channel
$W$ with iid input law $p$. For the iid input-output pairs $(X_j,Y_j)$ of joint law $p(x)W(y|x)$,
let $q$ be the output marginal. As $n$ tends to infinity, the block information density divided
by $n$, the average of $\log_2(W(Y_j|X_j)/q(Y_j))$, converges in probability to the mutual
information in bits. The ratio is needed only on the support of the joint law.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 18.1, Proposition 18.2, and the proof of Theorem 19.8. -/
theorem informationDensity_tendstoInMeasure {α β Ω : Type*} [Finite α] [Finite β]
    [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF α) (W : α → PMF β)
    (Z : ℕ → Ω → α × β) (hZ : ∀ j, HasLaw (Z j) (channelJoint W p).toMeasure μ)
    (hi : iIndepFun Z μ) : TendstoInMeasure μ
      (fun n ω => (∑ j ∈ Finset.range n, channelInformationDensity p W (Z j ω)) / n)
      Filter.atTop (fun _ => finiteMutualInformation (channelJoint W p)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let d := channelInformationDensity p W
  have hd : Measurable d := measurable_of_countable d
  have hm := (hZ 0).integral_comp hd.aestronglyMeasurable
  rw [PMF.integral_eq_sum] at hm
  change (∫ ω, (d ∘ Z 0) ω ∂μ) = ∑ z, ((channelJoint W p) z).toReal * d z at hm
  rw [mean_density] at hm
  have hl := strong_law_ae (μ := μ) (fun i => d ∘ Z i)
    ((hZ 0).integrable_comp (f := d) .of_finite)
    (fun i j hij => (hi.indepFun hij).comp hd hd)
    (fun i => ((hZ i).identDistrib (hZ 0)).comp hd)
  rw [← hm]
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    simp only [div_eq_mul_inv]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hd.comp_aemeasurable (hZ i).aemeasurable).aestronglyMeasurable).mul
        aestronglyMeasurable_const
  · simpa only [smul_eq_mul, mul_comm ((↑_ : ℝ)⁻¹), ← div_eq_mul_inv,
      Function.comp_apply]
      using hl

end InformationTheory
