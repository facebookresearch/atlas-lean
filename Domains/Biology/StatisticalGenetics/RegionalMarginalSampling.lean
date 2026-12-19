/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MixedModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regional marginal sampling

Conditional sampling moments and Gaussian laws for fixed standardized regional genotypes.

## Main results

* `conditional_moments_joint_gaussian`:
  marginal and invertible joint moments, covariance approximation error, and Gaussian laws.

## References

B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., "Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores", American Journal of Human
Genetics 97 (2015), 576–592, Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.001.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.RegionalMarginalSampling

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics

private theorem conditional_transform
    (N M K : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Ω → EuclideanSpace ℝ (Fin M)) (ε : Ω → EuclideanSpace ℝ (Fin N))
    (hβ : Measurable β) (hε : Measurable ε)
    (f : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin K)) (hf : Measurable f) :
    ∀ᵐ b ∂μ.map β,
      condDistrib (fun ω => f (β ω, ε ω)) β μ b =
        (condDistrib ε β μ b).map (fun e => f (b, e)) := by
  let κ := (Kernel.id ×ₖ condDistrib ε β μ).map f
  have hκ (b : EuclideanSpace ℝ (Fin M)) :
      κ b = (condDistrib ε β μ b).map (fun e => f (b, e)) := by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hf measurable_prodMk_left]
    rfl
  have hκm : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hf
  have hlaw : μ.map (fun ω => (β ω, f (β ω, ε ω))) = (μ.map β) ⊗ₘ κ := by
    rw [show μ.map (fun ω => (β ω, f (β ω, ε ω))) =
        (μ.map (fun ω => (β ω, ε ω))).map (fun p => (p.1, f p)) by
      rw [Measure.map_map (measurable_fst.prodMk hf) (hβ.prodMk hε)]; rfl,
      ← compProd_map_condDistrib hβ.aemeasurable hε.aemeasurable]
    ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
      Measure.compProd_apply ((measurable_fst.prodMk hf) hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro b
    rw [hκ]
    rw [Measure.map_apply (show Measurable (fun e => f (b, e)) from
      hf.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hβ.aemeasurable
    (hf.comp (hβ.prodMk hε)).aemeasurable hlaw] with b hb
  exact hb.trans (hκ b)

private theorem marginal_memLp
    (N M : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure ν]
    (X : Matrix (Fin N) (Fin M) ℝ) (b : EuclideanSpace ℝ (Fin M))
    (hL2 : ∀ i, MemLp (fun e : EuclideanSpace ℝ (Fin N) => e i) 2 ν) (j : Fin M) :
    MemLp (fun e => MixedModel.marginalEffect X b.ofLp (fun i z => z i) j e) 2 ν := by
  unfold MixedModel.marginalEffect
  simpa only [div_eq_mul_inv, Pi.add_apply] using (memLp_finsetSum _ fun i _ =>
    ((memLp_const _).add (hL2 i)).const_mul _).mul_const (N : ℝ)⁻¹

private theorem marginal_moments
    (N M : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure ν]
    (X : Matrix (Fin N) (Fin M) ℝ) (b : EuclideanSpace ℝ (Fin M)) (s : ℝ)
    (hL2 : ∀ i, MemLp (fun e : EuclideanSpace ℝ (Fin N) => e i) 2 ν)
    (hm : ∀ i, ∫ e : EuclideanSpace ℝ (Fin N), e i ∂ν = 0)
    (hc : ∀ i k, cov[fun e : EuclideanSpace ℝ (Fin N) => e i,
      fun e : EuclideanSpace ℝ (Fin N) => e k; ν] = if i = k then s else 0) :
    (∀ j, ∫ e, MixedModel.marginalEffect X b.ofLp (fun i z => z i) j e ∂ν =
      (toEuclideanLin (LDScore.ldCorr X) b) j) ∧
    (∀ j k, cov[fun e => MixedModel.marginalEffect X b.ofLp (fun i z => z i) j e,
      fun e => MixedModel.marginalEffect X b.ofLp (fun i z => z i) k e; ν] =
        s / (N : ℝ) * LDScore.ldCorr X j k) := by
  have hmean (j : Fin M) := MixedModel.integral_marginalEffect X b.ofLp
    (fun i => (hL2 i).integrable (by norm_num)) hm j
  have hsecond (i k : Fin N) : ∫ e : EuclideanSpace ℝ (Fin N), e i * e k ∂ν =
      if i = k then s else 0 := by
    simpa only [covariance, hm, sub_zero] using hc i k
  constructor
  · intro j
    exact hmean j
  · intro j k
    simp only [covariance, hmean]
    exact MixedModel.integral_marginalEffect_sub_mul X b.ofLp
      (fun i k => (hL2 i).integrable_mul (hL2 k)) hsecond j k

private theorem linear_moments
    (N M : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure ν]
    (A : Matrix (Fin M) (Fin N) ℝ) (m : EuclideanSpace ℝ (Fin N))
    (C : Matrix (Fin N) (Fin N) ℝ)
    (hL2 : ∀ i, MemLp (fun e : EuclideanSpace ℝ (Fin N) => e i) 2 ν)
    (hm : ∀ i, ∫ e : EuclideanSpace ℝ (Fin N), e i ∂ν = m i)
    (hc : ∀ i k, cov[fun e : EuclideanSpace ℝ (Fin N) => e i,
      fun e : EuclideanSpace ℝ (Fin N) => e k; ν] = C i k) :
    (∀ j, ∫ e, (toEuclideanLin A e) j ∂ν = (toEuclideanLin A m) j) ∧
    (∀ j k, cov[fun e => (toEuclideanLin A e) j,
      fun e => (toEuclideanLin A e) k; ν] = (A * C * Aᵀ) j k) := by
  constructor
  · intro j
    change ∫ e, (∑ i, A j i * e i) ∂ν = ∑ i, A j i * m i
    rw [integral_finsetSum _ fun i _ => ((hL2 i).integrable (by norm_num)).const_mul _]
    simp_rw [integral_const_mul, hm]
  · intro j k
    change cov[fun e => ∑ i, A j i * e i, fun e => ∑ l, A k l * e l; ν] = _
    rw [covariance_fun_sum_fun_sum (fun i => (hL2 i).const_mul (A j i))
      (fun l => (hL2 l).const_mul (A k l))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- **Sampling moments of regional marginal effect estimates**: for fixed standardized
regional genotypes, `Y = X β + ε` and residuals with conditional mean zero and conditional
covariance `(1 - h2) I`, the marginal estimates `Xᵀ Y / N` have conditional mean `D β` and
covariance `((1 - h2) / N) D`, where `D = Xᵀ X / N`. If `D` is invertible, the joint estimates
`D⁻¹ β̃` are conditionally unbiased with covariance `((1 - h2) / N) D⁻¹`.

The finite sample has `N > 0`. Measurability and square integrability under almost every
conditional residual law make the stated finite conditional moments well-defined; no
integrability or distributional restriction on the effect prior is imposed. Conditioning
is expressed using regular conditional distributions, with equalities almost everywhere
under the law of `β`. The matrix orientation follows the repository convention.

The LDpred approximation `β̃ | β ≈ N(D β, D / N)` is a Gaussian modelling approximation:
conditional moments alone do not imply normality. The final clauses bound each entry of the
covariance error by `|h2| / N`, give the exact Gaussian law `N(D β, ((1 - h2) / N) D)` when the
conditional residual law is `N(0, (1 - h2) I)`, and state that adding `N(0, D / N)` noise to
`D b` gives `N(D b, D / N)`, so the surrogate can be simulated from `D` alone. Small regional
heritability controls the covariance error, not a distance to a Gaussian law. The source does
not prove the covariance-error bound or the last identity: it states only that the covariance
simplifies to `D / N` when the regional heritability is small and that `D` suffices to simulate
the estimates.

Source: B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., "Modeling Linkage
Disequilibrium Increases Accuracy of Polygenic Risk Scores", American Journal of Human
Genetics 97 (2015), 576–592, Appendix A, https://doi.org/10.1016/j.ajhg.2015.09.001. -/
public theorem conditional_moments_joint_gaussian
    (N M : ℕ) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Matrix (Fin N) (Fin M) ℝ) (hX : LDScore.IsStandardized X)
    (β : Ω → EuclideanSpace ℝ (Fin M)) (ε : Ω → EuclideanSpace ℝ (Fin N))
    (hβ : Measurable β) (hε : Measurable ε) (h2 : ℝ)
    (hεL2 : ∀ᵐ b ∂μ.map β, ∀ i,
      MemLp (fun e : EuclideanSpace ℝ (Fin N) => e i) 2 (condDistrib ε β μ b))
    (hmean : ∀ᵐ b ∂μ.map β, ∀ i,
      ∫ e : EuclideanSpace ℝ (Fin N), e i ∂condDistrib ε β μ b = 0)
    (hcov : ∀ᵐ b ∂μ.map β, ∀ i k,
      cov[fun e : EuclideanSpace ℝ (Fin N) => e i,
        fun e : EuclideanSpace ℝ (Fin N) => e k; condDistrib ε β μ b] =
          if i = k then 1 - h2 else 0) :
    let D : Matrix (Fin M) (Fin M) ℝ := LDScore.ldCorr X
    let βmarg := fun ω => (WithLp.toLp 2 (fun j =>
      MixedModel.marginalEffect X (β ω).ofLp (fun i z => z i) j (ε ω)) : EuclideanSpace ℝ (Fin M))
    let βjoint := fun ω => toEuclideanLin D⁻¹ (βmarg ω)
    (∀ᵐ b ∂μ.map β, ∀ j,
      ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βmarg β μ b =
        (toEuclideanLin D b) j)
    ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
      cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
        fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βmarg β μ b] =
          ((1 - h2) / (N : ℝ)) * D j k)
    ∧ (IsUnit D →
      (∀ᵐ b ∂μ.map β, ∀ j,
        ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βjoint β μ b = b j)
      ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
        cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
          fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βjoint β μ b] =
            ((1 - h2) / (N : ℝ)) * D⁻¹ j k))
    ∧ (∀ᵐ b ∂μ.map β, ∀ j k,
      |cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
        fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βmarg β μ b] -
          D j k / (N : ℝ)| ≤ |h2| / (N : ℝ))
    ∧ ((∀ᵐ b ∂μ.map β,
        condDistrib ε β μ b = multivariateGaussian 0
          ((1 - h2) • (1 : Matrix (Fin N) (Fin N) ℝ))) →
      ∀ᵐ b ∂μ.map β, condDistrib βmarg β μ b =
        multivariateGaussian (toEuclideanLin D b) (((1 - h2) / (N : ℝ)) • D))
    ∧ (∀ b : EuclideanSpace ℝ (Fin M),
      (multivariateGaussian 0 ((1 / (N : ℝ)) • D)).map
          (fun z => toEuclideanLin D b + z) =
        multivariateGaussian (toEuclideanLin D b) ((1 / (N : ℝ)) • D))
    := by
  let D : Matrix (Fin M) (Fin M) ℝ := LDScore.ldCorr X
  let βmarg := fun ω => (WithLp.toLp 2 (fun j =>
    MixedModel.marginalEffect X (β ω).ofLp (fun i z => z i) j (ε ω)) :
      EuclideanSpace ℝ (Fin M))
  let βjoint := fun ω => toEuclideanLin D⁻¹ (βmarg ω)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  let A : Matrix (Fin M) (Fin N) ℝ := (1 / (N : ℝ)) • Xᵀ
  let f : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin M) := fun p => toEuclideanLin A (toEuclideanLin X p.1 + p.2)
  have hf : Measurable f := (continuous_toEuclideanLin A).measurable.comp
    (((continuous_toEuclideanLin X).measurable.comp measurable_fst).add measurable_snd)
  have hfj (b : EuclideanSpace ℝ (Fin M)) (e : EuclideanSpace ℝ (Fin N)) (j : Fin M) :
      f (b, e) j = MixedModel.marginalEffect X b.ofLp (fun i z => z i) j e := by
    change (∑ i, ((1 / (N : ℝ)) * X i j) * ((∑ k, X i k * b k) + e i)) =
      (∑ i, X i j * ((∑ k, X i k * b k) + e i)) / (N : ℝ)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmeq : βmarg = fun ω => f (β ω, ε ω) := by
    funext ω
    ext j
    exact (hfj (β ω) (ε ω) j).symm
  have hcd : ∀ᵐ b ∂μ.map β,
      condDistrib βmarg β μ b = (condDistrib ε β μ b).map (fun e => f (b, e)) := by
    rw [hmeq]
    exact conditional_transform N M M μ β ε hβ hε f hf
  have hbm : Measurable βmarg := by rw [hmeq]; exact hf.comp (hβ.prodMk hε)
  have hff (b : EuclideanSpace ℝ (Fin M)) : Measurable (fun e => f (b, e)) :=
    hf.comp measurable_prodMk_left
  have hmom : ∀ᵐ b ∂μ.map β,
      (∀ j, MemLp (fun z : EuclideanSpace ℝ (Fin M) => z j) 2
        (condDistrib βmarg β μ b)) ∧
      (∀ j, ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βmarg β μ b =
        (toEuclideanLin D b) j) ∧
      (∀ j k, cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
        fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βmarg β μ b] =
          ((1 - h2) / (N : ℝ)) * D j k) := by
    filter_upwards [hcd, hεL2, hmean, hcov] with b hb hL2 hm hc
    obtain ⟨hm', hc'⟩ := marginal_moments N M (condDistrib ε β μ b) X b (1 - h2) hL2 hm hc
    rw [hb]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [memLp_map_measure_iff (by fun_prop :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z j) _)
        (hff b).aemeasurable]
      simpa only [Function.comp_def, hfj] using
        marginal_memLp N M (condDistrib ε β μ b) X b hL2 j
    · intro j
      rw [integral_map (hff b).aemeasurable
        (by fun_prop :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z j) _)]
      simpa only [hfj] using hm' j
    · intro j k
      rw [covariance_map (by fun_prop :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z j) _)
        (by fun_prop :
          AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z k) _) (hff b).aemeasurable]
      simpa only [Function.comp_def, hfj] using hc' j k
  have hDsym : Dᵀ = D := by
    ext j k
    change (∑ i, X i k * X i j) / (N : ℝ) = (∑ i, X i j * X i k) / (N : ℝ)
    simp only [mul_comm]
  have hAX : A * X = D := by
    ext j k
    change (∑ i, ((1 / (N : ℝ)) * X i j) * X i k) =
      (∑ i, X i j * X i k) / (N : ℝ)
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsignal (b : EuclideanSpace ℝ (Fin M)) :
      toEuclideanLin A (toEuclideanLin X b) = toEuclideanLin D b := by
    ext j
    change (A *ᵥ (X *ᵥ b.ofLp)) j = (D *ᵥ b.ofLp) j
    rw [mulVec_mulVec, hAX]
  have hfb (b : EuclideanSpace ℝ (Fin M)) (e : EuclideanSpace ℝ (Fin N)) :
      f (b, e) = toEuclideanLin D b + toEuclideanLin A e := by
    rw [show f (b, e) = toEuclideanLin A (toEuclideanLin X b + e) from rfl,
      map_add, hsignal]
  refine ⟨hmom.mono fun b hb => hb.2.1, hmom.mono fun b hb => hb.2.2, ?_, ?_, ?_, ?_⟩
  · intro hD
    have hinv : D⁻¹ * D = 1 :=
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
    have hIt : (D⁻¹)ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hDsym]
    have hmeanInv (b : EuclideanSpace ℝ (Fin M)) :
        toEuclideanLin D⁻¹ (toEuclideanLin D b) = b := by
      ext j
      change (D⁻¹ *ᵥ (D *ᵥ b.ofLp)) j = b j
      rw [mulVec_mulVec, hinv, one_mulVec]
    have hcovInv : D⁻¹ * (((1 - h2) / (N : ℝ)) • D) * (D⁻¹)ᵀ =
        ((1 - h2) / (N : ℝ)) • D⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hinv, Matrix.one_mul, hIt]
    have hIm : Measurable (toEuclideanLin D⁻¹) := (continuous_toEuclideanLin D⁻¹).measurable
    have hjcd : ∀ᵐ b ∂μ.map β,
        condDistrib βjoint β μ b = (condDistrib βmarg β μ b).map (toEuclideanLin D⁻¹) := by
      filter_upwards [condDistrib_comp hβ.aemeasurable hbm.aemeasurable hIm] with b hb
      exact hb.trans (Kernel.map_apply _ hIm b)
    have hjmom : ∀ᵐ b ∂μ.map β,
        (∀ j, ∫ z : EuclideanSpace ℝ (Fin M), z j ∂condDistrib βjoint β μ b = b j) ∧
        (∀ j k, cov[fun z : EuclideanSpace ℝ (Fin M) => z j,
          fun z : EuclideanSpace ℝ (Fin M) => z k; condDistrib βjoint β μ b] =
            ((1 - h2) / (N : ℝ)) * D⁻¹ j k) := by
      filter_upwards [hmom, hjcd] with b hb hj
      obtain ⟨hm, hc⟩ := linear_moments M M (condDistrib βmarg β μ b) D⁻¹
        (toEuclideanLin D b) (((1 - h2) / (N : ℝ)) • D) hb.1 hb.2.1 hb.2.2
      rw [hmeanInv] at hm
      rw [hcovInv] at hc
      rw [hj]
      constructor
      · intro j
        rw [integral_map hIm.aemeasurable
          (by fun_prop :
            AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z j) _)]
        exact hm j
      · intro j k
        rw [covariance_map
          (by fun_prop :
            AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z j) _)
          (by fun_prop :
            AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) => z k) _)
          hIm.aemeasurable]
        exact hc j k
    exact ⟨hjmom.mono fun b hb => hb.1, hjmom.mono fun b hb => hb.2⟩
  · filter_upwards [hmom] with b hb
    intro j k
    rw [hb.2.2 j k]
    have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hbound : |D j k| ≤ 1 := by
      have hs := hX.ldCorr_sq_le_one j k
      change |LDScore.ldCorr X j k| ≤ 1
      nlinarith [sq_abs (LDScore.ldCorr X j k), abs_nonneg (LDScore.ldCorr X j k)]
    calc
      |((1 - h2) / (N : ℝ)) * D j k - D j k / (N : ℝ)| =
          |h2| * |D j k| / (N : ℝ) := by
        rw [show ((1 - h2) / (N : ℝ)) * D j k - D j k / (N : ℝ) =
          -(h2 * D j k / (N : ℝ)) by ring, abs_neg, abs_div, abs_mul, abs_of_pos hn]
      _ ≤ |h2| / (N : ℝ) := by
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left hbound (abs_nonneg h2)) hn.le
  · intro hgauss
    have hAt : Aᵀ = (1 / (N : ℝ)) • X := by
      rw [show A = (1 / (N : ℝ)) • Xᵀ from rfl, Matrix.transpose_smul,
        Matrix.transpose_transpose]
    have hAAt : A * Aᵀ = (1 / (N : ℝ)) • D := by
      rw [hAt, Matrix.mul_smul, hAX]
    have hAC : A * ((1 - h2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * Aᵀ =
        ((1 - h2) / (N : ℝ)) • D := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hAAt, smul_smul]
      congr 1
      ring
    filter_upwards [hcd, hgauss, hcov, hεL2] with b hb hg hc hL2
    let i : Fin N := ⟨0, hN⟩
    have hs : 0 ≤ 1 - h2 := by
      have hi := hc i i
      rw [ite_eq_left rfl, covariance_self (hL2 i).aestronglyMeasurable.aemeasurable] at hi
      rw [← hi]
      exact variance_nonneg _ _
    have hS : ((1 - h2) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul hs
    rw [hb, hg]
    have hfeq : (fun e => f (b, e)) =
        (fun z => toEuclideanLin D b + z) ∘ toEuclideanLin A := by
      funext e
      exact hfb b e
    rw [hfeq, ← Measure.map_map (by fun_prop) (continuous_toEuclideanLin A).measurable,
      map_toEuclideanLin_multivariateGaussian A 0 hS, map_zero, hAC,
      map_add_multivariateGaussian, add_zero]
  · intro b
    simpa only [add_zero] using
      map_add_multivariateGaussian (toEuclideanLin D b) 0 ((1 / (N : ℝ)) • D)

end Domains.Biology.StatisticalGenetics.RegionalMarginalSampling
