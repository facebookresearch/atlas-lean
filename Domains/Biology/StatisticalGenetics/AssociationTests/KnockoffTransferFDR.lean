/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.KnockoffWeightedLasso
public import MathlibExt.Probability.Statistics.MultipleTesting.KnockoffFDR
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Transfer of the joint null-flip law and of the FDR guarantee

The model-X construction enters through the measure-preserving null swaps
of each raw environment, not through a claimed construction of knockoffs.
For external-only weighting the prior lives on an independent product factor.
For pooled weighting it can depend on the target, but must be invariant
under the same simultaneous null swaps that preserve the pooled law.

Source: Li, Ren, Sabatti and Sesia, <https://doi.org/10.1007/s13571-022-00297-y>,
Propositions 2.1–2.3 and Appendix A.
-/

@[expose] public section

open Finset MeasureTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.Statistics.MultipleTesting.Knockoff
open MathlibExt.Probability.KnockoffFDRWanted

namespace Domains.Biology.StatisticalGenetics.KnockoffTransfer

variable {p n : ℕ}

/-- The statistic's joint law is invariant under any subset of null flips.
This formulation fixes zero coordinates and does not call their signs coins.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A. -/
def NullFlipLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Finset (Fin p)) (W : Ω → Fin p → ℝ) : Prop :=
  ∀ S ⊆ H, μ.map (fun ω => flipSigns S (W ω)) = μ.map W

private theorem measurable_flip (S : Finset (Fin p)) :
    Measurable (flipSigns S : (Fin p → ℝ) → Fin p → ℝ) := by
  refine measurable_pi_iff.2 fun j => ?_
  change Measurable (fun w : Fin p → ℝ => if j ∈ S then -w j else w j)
  split_ifs
  · exact (measurable_pi_apply j).neg
  · exact measurable_pi_apply j

private theorem measurable_sign : Measurable statisticSign := by
  unfold statisticSign
  exact measurable_const.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)

/-- A measurable statistic equivariant under measure-preserving null swaps
has the joint null-flip law. The input may include target and external data.

Derived here by mapping the invariant raw-data measure through the statistic.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.2–A.3. -/
theorem nullFlipLaw_of_equivariant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Finset (Fin p)) (swap : Finset (Fin p) → Ω → Ω) {W : Ω → Fin p → ℝ}
    (hW : Measurable W) (hSwap : ∀ S ⊆ H, MeasurePreserving (swap S) μ μ)
    (he : ∀ S ⊆ H, ∀ ω, W (swap S ω) = flipSigns S (W ω)) : NullFlipLaw μ H W := by
  intro S hS
  have hm := hSwap S hS
  calc μ.map (fun ω => flipSigns S (W ω)) = μ.map (W ∘ swap S) := by
         apply Measure.map_congr
         exact ae_of_all _ fun ω => (he S hS ω).symm
       _ = (μ.map (swap S)).map W := (Measure.map_map hW hm.measurable).symm
       _ = μ.map W := by rw [hm.map_eq]

/-- An independent external input can be carried through an equivariant
transformation of the target statistic without changing its null-flip law.
The external input is left fixed under the target sign flip.

Derived here from product pushforwards applied to the two measurable coordinates.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.1. -/
theorem nullFlipLaw_prod_transform {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) (ν : Measure B) [SFinite ν] (H : Finset (Fin p))
    {W : Ω → Fin p → ℝ} (hW : Measurable W) (hflip : NullFlipLaw μ H W)
    (G : (Fin p → ℝ) × B → Fin p → ℝ) (hG : Measurable G)
    (he : ∀ S ⊆ H, ∀ w b, G (flipSigns S w, b) = flipSigns S (G (w, b))) :
    NullFlipLaw (μ.prod ν) H (fun z => G (W z.1, z.2)) := by
  intro S hS
  let W' := fun ω => flipSigns S (W ω)
  have hW' : Measurable W' := (measurable_flip S).comp hW
  have hT (f : Ω → Fin p → ℝ) (hf : Measurable f) :
      Measurable (fun z : Ω × B => (f z.1, z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have h0 : (μ.prod ν).map (fun z : Ω × B => (W z.1, z.2)) = (μ.map W).prod ν := by
    change (μ.prod ν).map (Prod.map W id) = _
    rw [← Measure.map_prod_map μ ν hW measurable_id, Measure.map_id]
  have h1 : (μ.prod ν).map (fun z : Ω × B => (W' z.1, z.2)) = (μ.map W').prod ν := by
    change (μ.prod ν).map (Prod.map W' id) = _
    rw [← Measure.map_prod_map μ ν hW' measurable_id, Measure.map_id]
  calc (μ.prod ν).map (fun z => flipSigns S (G (W z.1, z.2))) =
        (μ.prod ν).map (G ∘ fun z => (W' z.1, z.2)) := by
          apply Measure.map_congr
          exact ae_of_all _ fun z => (he S hS (W z.1) z.2).symm
      _ = ((μ.map W').prod ν).map G := by
        rw [← Measure.map_map hG (hT _ hW'), h1]
      _ = ((μ.map W).prod ν).map G := by rw [hflip S hS]
      _ = _ := by
        rw [← h0, Measure.map_map hG (hT _ hW)]
        rfl

private theorem measurable_abs_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => |f ω|) := by
  simp_rw [abs_eq_max_neg]
  exact hf.max hf.neg

private theorem measurable_reorder (θ : ℝ) :
    Measurable (fun z : (Fin p → ℝ) × (Fin p → ℝ) => linearReorder θ z.1 z.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  have h₁ := (measurable_pi_apply j).comp (measurable_fst :
    Measurable (Prod.fst : (Fin p → ℝ) × (Fin p → ℝ) → Fin p → ℝ))
  have h₂ := (measurable_pi_apply j).comp (measurable_snd :
    Measurable (Prod.snd : (Fin p → ℝ) × (Fin p → ℝ) → Fin p → ℝ))
  exact (measurable_sign.comp h₁).mul
    ((measurable_const.mul (measurable_abs_real h₁)).add
      (measurable_const.mul (measurable_abs_real h₂)))

/-- Linear reordering using an independent external statistic has the
joint null-flip law. The source uses `θ ∈ [0,1]`; equivariance alone
works for all fixed real `θ`.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1. -/
theorem linearReorder_nullFlipLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (Fin p → ℝ)) [SFinite ν]
    (H : Finset (Fin p)) {W : Ω → Fin p → ℝ} (hW : Measurable W)
    (hflip : NullFlipLaw μ H W) (θ : ℝ) :
    NullFlipLaw (μ.prod ν) H (fun z => linearReorder θ (W z.1) z.2) :=
  nullFlipLaw_prod_transform μ ν H hW hflip (fun z => linearReorder θ z.1 z.2)
    (measurable_reorder θ) (fun S _ w b => linearReorder_flip θ S w b)

/-- The externally reordered knockoff+ filter controls FDR at `q`.
The result uses the offset-one threshold and ordinary false discovery proportion.

Derived here by applying the existing finite-sample knockoff+ bound.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.1;
Barber and Candès, <https://arxiv.org/abs/1404.5609>, Theorem 2. -/
theorem linearReorder_fdr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : Finset (Fin p)) {W : Ω → Fin p → ℝ} (hW : Measurable W)
    (hflip : NullFlipLaw μ H W) (θ q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    ∫ z, falseDiscoveryProportion H
      (knockoffSelection 1 q (linearReorder θ (W z.1) z.2)) ∂(μ.prod ν) ≤ q := by
  apply integral_falseDiscoveryProportion_knockoffSelection_one_le (μ.prod ν)
    ((measurable_reorder θ).comp ((hW.comp measurable_fst).prodMk measurable_snd)) H
    (linearReorder_nullFlipLaw μ ν H hW hflip θ) hq.1 hq.2

/-- Independent external multipliers preserve knockoff+ FDR. The statistical
identity does not require a sign restriction on fixed multipliers; when
multipliers are positive they also preserve the original signs.

Derived here using the same product transformation, with division by
positive external weights represented by their reciprocals.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.1;
Barber and Candès, <https://arxiv.org/abs/1404.5609>, Theorem 2. -/
theorem scaleStatistics_fdr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : Finset (Fin p)) {W : Ω → Fin p → ℝ} (hW : Measurable W)
    (hflip : NullFlipLaw μ H W) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    ∫ z, falseDiscoveryProportion H
      (knockoffSelection 1 q (scaleStatistics z.2 (W z.1))) ∂(μ.prod ν) ≤ q := by
  let G := fun z : (Fin p → ℝ) × (Fin p → ℝ) => scaleStatistics z.2 z.1
  have hG : Measurable G := measurable_pi_iff.2 fun j =>
    ((measurable_pi_apply j).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_fst)
  apply integral_falseDiscoveryProportion_knockoffSelection_one_le (μ.prod ν)
    (hG.comp ((hW.comp measurable_fst).prodMk measurable_snd)) H
    (nullFlipLaw_prod_transform μ ν H hW hflip G hG
      (fun S _ w a => scaleStatistics_flip S a w)) hq.1 hq.2

/-- Independent environments preserve the joint law under simultaneous flips
of variables that are null in every environment. The per-environment model-X
swap is an input: it must be measurable and preserve each environment's law.

Derived here by taking the product of the measure-preserving maps.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.3. -/
theorem pooled_swap_preserving {E : Type*} [Fintype E] {D : E → Type*}
    [∀ e, MeasurableSpace (D e)] (law : ∀ e, Measure (D e)) [∀ e, IsProbabilityMeasure (law e)]
    (nulls : E → Finset (Fin p)) (H : Finset (Fin p)) (hCommon : ∀ e, H ⊆ nulls e)
    (swap : ∀ e, Finset (Fin p) → D e → D e)
    (hLocal : ∀ e S, S ⊆ nulls e → MeasurePreserving (swap e S) (law e) (law e))
    (S : Finset (Fin p)) (hS : S ⊆ H) :
    MeasurePreserving (fun x e => swap e S (x e)) (Measure.pi law) (Measure.pi law) :=
  measurePreserving_pi law law fun e => hLocal e S (hS.trans (hCommon e))

private theorem measurable_coefficientStatistic {Ω : Type*} [MeasurableSpace Ω]
    {b : Ω → Fin p → Bool → ℝ} (hm : ∀ j k, Measurable (fun ω => b ω j k)) :
    Measurable (fun ω => coefficientStatistic (b ω)) :=
  measurable_pi_iff.2 fun j =>
    (measurable_abs_real (hm j false)).sub (measurable_abs_real (hm j true))

/-- A paired squared-loss lasso rule on a raw-data space. It uses a fixed
common `lambda` and positive pair weights invariant under the raw null swaps.
A tuned effective penalty can instead be stored in `prior` with `lambda = 1`,
but the resulting penalty must still be invariant; pairing alone does not
justify target-based tuning. This is not a general GLM or cross-validation
algorithm. The rule specifies an equivariant coefficient choice, which
suffices when minimizers are nonunique. Measurability is required separately
for the probability statements, and equivariance of the final statistic
alone suffices for the general null-flip transfer.

Derived here as a squared-loss specialization of the prior-informed procedure.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4, Propositions 2.2–2.3.
-/
structure WeightedLassoRule (Ω : Type*) (n p : ℕ) (H : Finset (Fin p))
    (swap : Finset (Fin p) → Ω → Ω) where
  design : Ω → PairedDesign n p
  prior : Ω → Fin p → ℝ
  lambda : ℝ
  coefficients : Ω → Fin p → Bool → ℝ
  positive_prior : ∀ ω j, 0 < prior ω j
  optimal : ∀ ω, IsPairedFit lambda (prior ω) (design ω) (coefficients ω)
  paired_design_swap : ∀ S ⊆ H, ∀ ω, design (swap S ω) = swapDesign S (design ω)
  prior_invariant : ∀ S ⊆ H, ∀ ω, prior (swap S ω) = prior ω
  equivariant_choice : ∀ S ⊆ H, ∀ ω,
    coefficients (swap S ω) = swapCoefficients S (coefficients ω)

/-- For independent external weights or admissible pooled weights, a
measurable equivariant lasso fit gives the joint null-flip law. The raw
swap acts on the target only for external-only weighting and simultaneously
on every environment for the pooled rule.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.2–A.3. -/
theorem weightedLasso_nullFlipLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Finset (Fin p)) (swap : Finset (Fin p) → Ω → Ω)
    (rule : WeightedLassoRule Ω n p H swap)
    (hm : ∀ j k, Measurable (fun ω => rule.coefficients ω j k))
    (hSwap : ∀ S ⊆ H, MeasurePreserving (swap S) μ μ) :
    NullFlipLaw μ H (fun ω => coefficientStatistic (rule.coefficients ω)) := by
  apply nullFlipLaw_of_equivariant μ H swap (measurable_coefficientStatistic hm) hSwap
  intro S hS ω
  rw [rule.equivariant_choice S hS ω, coefficientStatistic_swap]

/-- The knockoff+ false discovery rate of the weighted-lasso rule. This
covers the external and simultaneous pooled swap once the corresponding
raw law invariance has been checked.

Derived here from joint null-flip invariance and the existing knockoff+ theorem.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Propositions 2.2–2.3;
Barber and Candès, <https://arxiv.org/abs/1404.5609>, Theorem 2. -/
theorem weightedLasso_fdr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : Finset (Fin p)) (swap : Finset (Fin p) → Ω → Ω)
    (rule : WeightedLassoRule Ω n p H swap)
    (hm : ∀ j k, Measurable (fun ω => rule.coefficients ω j k))
    (hSwap : ∀ S ⊆ H, MeasurePreserving (swap S) μ μ) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    ∫ ω, falseDiscoveryProportion H
      (knockoffSelection 1 q (coefficientStatistic (rule.coefficients ω))) ∂μ ≤ q :=
  integral_falseDiscoveryProportion_knockoffSelection_one_le μ
    (measurable_coefficientStatistic hm) H (weightedLasso_nullFlipLaw μ H swap rule hm hSwap)
    hq.1 hq.2

/-- For a unique minimizing coefficient vector, one need not separately
assume equivariant tie breaking: the symmetric objective and invariant prior
force the swapped coefficient vector to be the minimizer of the swapped data.

Derived here by transporting the optimizer and applying uniqueness there.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.2–A.3. -/
theorem equivariant_choice_of_unique {Ω : Type*} (H : Finset (Fin p))
    (swap : Finset (Fin p) → Ω → Ω) (lam : ℝ) (prior : Ω → Fin p → ℝ)
    (design : Ω → PairedDesign n p) (fit : Ω → Fin p → Bool → ℝ)
    (hD : ∀ S ⊆ H, ∀ ω, design (swap S ω) = swapDesign S (design ω))
    (hP : ∀ S ⊆ H, ∀ ω, prior (swap S ω) = prior ω)
    (hFit : ∀ ω, IsPairedFit lam (prior ω) (design ω) (fit ω))
    (hUnique : ∀ ω b, IsPairedFit lam (prior ω) (design ω) b → b = fit ω) :
    ∀ S ⊆ H, ∀ ω, fit (swap S ω) = swapCoefficients S (fit ω) := by
  intro S hS ω
  have he := (hFit ω).swap S
  rw [← hD S hS ω, ← hP S hS ω] at he
  exact (hUnique (swap S ω) _ he).symm

/-- In external-only weighting, swapping target data preserves the independent
product law and leaves external data fixed. A prior that is a function of
the external coordinate alone is therefore invariant under this swap.

Derived here from product pushforward and the target null exchangeability.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Appendix A.2. -/
theorem targetSwap_prod_preserving {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) [SFinite ν] {swap : Ω → Ω}
    (h : MeasurePreserving swap μ μ) :
    MeasurePreserving (fun z : Ω × E => (swap z.1, z.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨(h.measurable.comp measurable_fst).prodMk measurable_snd, ?_⟩
  change (μ.prod ν).map (Prod.map swap id) = μ.prod ν
  rw [← Measure.map_prod_map μ ν h.measurable measurable_id, h.map_eq, Measure.map_id]

/-- The paired squared-loss filter on an independent product space with a
target-only swap controls ordinary FDR at level `q`. The prior can be any
invariant function on the product space satisfying the rule; an external-only
prior is a sufficient special case.

Derived here by lifting the target model-X law to the product experiment.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
theorem externalLasso_fdr {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : Finset (Fin p)) (swap : Finset (Fin p) → Ω → Ω)
    (hSwap : ∀ S ⊆ H, MeasurePreserving (swap S) μ μ)
    (rule : WeightedLassoRule (Ω × E) n p H (fun S z => (swap S z.1, z.2)))
    (hm : ∀ j k, Measurable (fun z => rule.coefficients z j k)) (q : ℝ)
    (hq : q ∈ Set.Icc 0 1) :
    ∫ z, falseDiscoveryProportion H
      (knockoffSelection 1 q (coefficientStatistic (rule.coefficients z))) ∂(μ.prod ν) ≤ q :=
  weightedLasso_fdr (μ.prod ν) H _ rule hm
    (fun S hS => targetSwap_prod_preserving μ ν (hSwap S hS)) q hq

/-- The pooled squared-loss result, with independently distributed raw
environments, common target nulls, and a prior invariant under their
simultaneous swaps. The rule can use the target design for the final fit
as in the article; the statement permits any equivariant design map.

Derived here by combining the product swap with the target-fit sign contrast.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.3 and Appendix A.3.
-/
theorem pooledLasso_fdr {E : Type*} [Fintype E] {D : E → Type*}
    [∀ e, MeasurableSpace (D e)] (law : ∀ e, Measure (D e)) [∀ e, IsProbabilityMeasure (law e)]
    (nulls : E → Finset (Fin p)) (H : Finset (Fin p)) (hCommon : ∀ e, H ⊆ nulls e)
    (swap : ∀ e, Finset (Fin p) → D e → D e)
    (hLocal : ∀ e S, S ⊆ nulls e → MeasurePreserving (swap e S) (law e) (law e))
    (rule : WeightedLassoRule (∀ e, D e) n p H (fun S x e => swap e S (x e)))
    (hm : ∀ j k, Measurable (fun z => rule.coefficients z j k)) (q : ℝ)
    (hq : q ∈ Set.Icc 0 1) :
    ∫ z, falseDiscoveryProportion H
      (knockoffSelection 1 q (coefficientStatistic (rule.coefficients z)))
        ∂(Measure.pi law) ≤ q :=
  weightedLasso_fdr (Measure.pi law) H _ rule hm
    (pooled_swap_preserving law nulls H hCommon swap hLocal) q hq

end Domains.Biology.StatisticalGenetics.KnockoffTransfer
