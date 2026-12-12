/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Slutsky
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Normal confidence bands for independent estimates with different rates

A normalized contrast can have weights which do not converge as the relative sample sizes
change. Every subsequence of the weights has a convergent subsequence on the unit sphere;
the Gaussian contrast has the same standard normal law in every limiting direction.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

private theorem standardNormal_weighted_sum {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) :
    HasLaw (fun x : ι → ℝ ↦ ∑ i, w i * x i) (gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let X := fun (i : ι) (x : ι → ℝ) ↦ w i * x i
  have hX (i : ι) : HasLaw (X i) (gaussianReal 0 (.mk (w i ^ 2) (sq_nonneg _))) P := by
    have he : HasLaw (Function.eval i : (ι → ℝ) → ℝ) (gaussianReal 0 1) P :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw
    simpa [X] using gaussianReal_const_mul he (w i)
  have hInd : iIndepFun X P :=
    iIndepFun_pi (fun i ↦ (measurable_const.mul measurable_id).aemeasurable)
  have hSum := hInd.hasGaussianLaw_fun_sum (fun i ↦ (hX i).hasGaussianLaw)
  have hMean : ∫ x, ∑ i, X i x ∂P = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hX i).hasGaussianLaw.integrable)]
    simp [fun i ↦ (hX i).integral_eq, integral_id_gaussianReal]
  have hVar : Var[fun x ↦ ∑ i, X i x; P] = 1 := by
    rw [show (fun x ↦ ∑ i, X i x) = ∑ i, X i by ext x; simp]
    rw [IndepFun.variance_sum (fun i _ ↦ (hX i).hasGaussianLaw.memLp_two)
      (fun _ _ _ _ hij ↦ hInd.indepFun hij)]
    simpa only [fun i ↦ (hX i).variance_eq, variance_id_gaussianReal, NNReal.coe_mk] using hw
  refine ⟨hSum.aemeasurable, ?_⟩
  simpa only [hMean, hVar, Real.toNNReal_one] using hSum.map_eq_gaussianReal

/-- For a finite collection of independent cohorts on probability spaces `(Ωᵢ, Pᵢ)`,
suppose each pair of real-valued statistics `(Uᵢₖ, Vᵢₖ)` converges jointly in distribution
to `(Z, 1)` with `Z` standard normal. For any deterministic weights with `∑ᵢ wₖᵢ² = 1`
in every row and any real critical value `z`, the probability of
`|∑ᵢ wₖᵢ Uᵢₖ| ≤ z √(∑ᵢ wₖᵢ² Vᵢₖ)` tends to the standard normal mass of `[-z,z]`.
Sampling is under the product measure; no limit of the weights is needed. Square roots
are the total real square roots, so negative finite-sample variance estimates give zero.

Sources: derived here from Slutsky's theorem and the normal linear combination rule;
McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>, motivates the unequal sample sizes. -/
theorem tendsto_weighted_normal_band {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (T : (i : ι) → ℕ → Ω i → ℝ × ℝ) (w : ℕ → ι → ℝ) (hw : ∀ k, ∑ i, w k i ^ 2 = 1)
    (hT : ∀ i, TendstoInDistribution (T i) atTop (fun x : ℝ ↦ (x, (1 : ℝ)))
      (fun _ ↦ P i) (gaussianReal 0 1)) (z : ℝ) :
    Tendsto (fun k ↦ (Measure.pi P).real {ω | |∑ i, w k i * (T i k (ω i)).1| ≤
      z * Real.sqrt (∑ i, w k i ^ 2 * (T i k (ω i)).2)}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) := by
  classical
  let γ := gaussianReal 0 1
  let G := Measure.pi fun _ : ι ↦ γ
  let Y := fun k (ω : (i : ι) → Ω i) i ↦ T i k (ω i)
  let Z := fun (x : ι → ℝ) i ↦ (x i, (1 : ℝ))
  have hjoint : TendstoInDistribution Y atTop Z (fun _ ↦ Measure.pi P) G := by
    have hm (i : ι) (k : ℕ) := (hT i).forall_aemeasurable k
    let m (k : ℕ) (i : ι) : ProbabilityMeasure (ℝ × ℝ) := ⟨(P i).map (T i k), inferInstance⟩
    let m₀ : ι → ProbabilityMeasure (ℝ × ℝ) := fun _ ↦ ⟨γ.map (fun x : ℝ ↦ (x, (1 : ℝ))),
      inferInstance⟩
    have hlim : Tendsto m atTop (𝓝 m₀) := tendsto_pi_nhds.mpr fun i ↦ (hT i).tendsto
    refine ⟨fun k ↦ .of_eval fun i ↦ (hm i k).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval P i), .of_eval fun i ↦
      ((measurable_pi_apply i).prodMk measurable_const).aemeasurable, ?_⟩
    have hs (j : ℕ) : (⟨(Measure.pi P).map (Y j), inferInstance⟩ : ProbabilityMeasure _) =
        ProbabilityMeasure.pi (m j) := Subtype.ext (Measure.pi_map_pi (fun i ↦ hm i j))
    have h₀ : (⟨G.map Z, inferInstance⟩ : ProbabilityMeasure _) = ProbabilityMeasure.pi m₀ :=
      Subtype.ext (Measure.pi_map_pi (fun _ ↦ (measurable_id.prodMk measurable_const).aemeasurable))
    simp_rw [hs, h₀]
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hlim
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hb (k : ℕ) : w (ns k) ∈ Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    have hsq (i : ι) : w (ns k) i ^ 2 ≤ 1 := hw (ns k) ▸
      Finset.single_le_sum (f := fun j ↦ w (ns k) j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact ⟨fun i ↦ by dsimp; nlinarith [hsq i], fun i ↦ by dsimp; nlinarith [hsq i]⟩
  obtain ⟨a, _, ms, hms, ha⟩ := isCompact_Icc.tendsto_subseq hb
  refine ⟨ms, ?_⟩
  let k := ns ∘ ms
  have hk := hns.comp hms.tendsto_atTop
  have hwlim : Tendsto (fun j ↦ w (k j)) atTop (𝓝 a) := ha
  have haNorm : ∑ i, a i ^ 2 = 1 := by
    have hcont : Continuous (fun b : ι → ℝ ↦ ∑ i, b i ^ 2) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp hwlim
    exact tendsto_nhds_unique h (by simpa only [Function.comp_def, hw] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))))
  let f := fun b : (ι → ℝ × ℝ) × (ι → ℝ) ↦ |∑ i, b.2 i * (b.1 i).1| -
    z * Real.sqrt (∑ i, b.2 i ^ 2 * (b.1 i).2)
  have hd := (hjoint.comp_tendsto hk).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := f) (by dsimp [f]; fun_prop) (tendstoInMeasure_const_of_tendsto hwlim)
    (fun _ ↦ aemeasurable_const)
  let L := fun x : ι → ℝ ↦ ∑ i, a i * x i
  have hL : HasLaw L γ G := standardNormal_weighted_sum a haNorm
  have hLimFun : (fun x ↦ f (Z x, a)) = fun x ↦ |L x| - z := by
    funext x; simp [f, Z, L, haNorm]
  rw [hLimFun] at hd
  have hγ : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num)
  have hnull : G.map (fun x ↦ |L x| - z) (frontier (Set.Iic 0)) = 0 := by
    rw [frontier_Iic, Measure.map_apply_of_aemeasurable hd.aemeasurable_limit (by measurability)]
    have hzero : γ ({-z, z} : Set ℝ) = 0 :=
      ((Set.finite_singleton z).insert (-z)).countable.measure_zero γ
    refine measure_mono_null (t := L ⁻¹' ({-z, z} : Set ℝ)) ?_ ?_
    · intro x hx; change |L x| - z = 0 at hx
      rcases le_total 0 (L x) with h | h
      · exact Or.inr (by simpa [abs_of_nonneg h, sub_eq_zero] using hx)
      · exact Or.inl (by rw [abs_of_nonpos h] at hx; linarith)
    · rwa [← Measure.map_apply_of_aemeasurable hL.aemeasurable (by measurability), hL.map_eq]
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hd.tendsto hnull
  have hr := (ENNReal.tendsto_toReal
    (measure_ne_top (G.map (fun x ↦ |L x| - z)) (Set.Iic 0))).comp hport
  have target : (G.map (fun x ↦ |L x| - z)).real (Set.Iic 0) = γ.real (Set.Icc (-z) z) := by
    rw [map_measureReal_apply_of_aemeasurable hd.aemeasurable_limit measurableSet_Iic,
      ← hL.map_eq, map_measureReal_apply_of_aemeasurable hL.aemeasurable measurableSet_Icc]
    congr 1; ext x; simp [abs_le]
  rw [← target]
  refine hr.congr ?_
  intro j
  change ((Measure.pi P).map _).real (Set.Iic 0) = _
  rw [map_measureReal_apply_of_aemeasurable (hd.forall_aemeasurable j) measurableSet_Iic]
  congr 1; ext ω; simp [f, Y, k]

end ProbabilityTheory
