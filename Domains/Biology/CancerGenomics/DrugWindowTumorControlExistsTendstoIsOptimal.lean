/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowTumorControl
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Penalty approximation of the drug-window-constrained optimal control

For the anti-tumor therapy model of `Domains.Biology.CancerGenomics.DrugWindowTumorControl`, this
module proves `exists_tendsto_isOptimal`: under hypotheses (i)–(ii) and the window compatibility
condition (6), solutions `(Y ε, G ε, U ε)` of the penalized problems (P_ε) converge, along a
sequence `εₘ → 0⁺`, to a solution `(ŷ, ĝ, û)` of the window-constrained Problem (P): the supplies
weakly in `L²(0, T)`, the tumor densities strongly in `L²(Q)` and the drug concentrations strongly
in `L²(0, T)`.

## Proof outline

* **Rescaling in time.** If `(y, g)` is a weak solution with coefficient `c` and `β` is a `C¹`
  function of time with `β 0 = 1`, then `(β y, β g)` is a weak solution with coefficient
  `c + β' / β`. Rescaling the state of one supply by `exp (∫ (d(s_u) - d(s_{u₀})))` therefore
  gives a state of every other supply `u`, with no existence theory for the parabolic problem.
* **Uniqueness.** A homogeneous energy-class weak solution `w` vanishes: testing with
  `θ(t) ∫ θ w(·, x)` (approximated through the energy class) shows that
  `s ↦ ∫_Ω (∫ θ(· + s) w)²` is nondecreasing, so all time averages of `w` vanish, and moments
  together with the Weierstrass theorem give `w = 0`.
* **Compactness and limits.** The penalized supplies are bounded in `L²(0, T)`, so a subsequence
  converges weakly (sequential Banach–Alaoglu); the concentrations then converge pointwise and
  in `L²(0, T)`, the penalties tend to zero so the limit lies in the window, the states converge
  by uniqueness and dominated convergence, and the limit is optimal by weak lower
  semicontinuity of the cost.

## References

* A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 3 and its proof,
  <https://doi.org/10.48550/arXiv.2407.08345>.
-/

open Real Set Filter Topology MeasureTheory
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

section Helpers

private theorem exists_weak_limit {T C : ℝ} (U : ℕ → ℝ → ℝ)
    (hU : ∀ m, MemLp (U m) 2 (volume.restrict (Ioo 0 T)))
    (hC : ∀ m, ∫ t in Ioo 0 T, U m t ^ 2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, MemLp u 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ v, MemLp v 2 (volume.restrict (Ioo 0 T)) →
        Tendsto (fun m => ∫ t in Ioo 0 T, U (φ m) t * v t) atTop
          (𝓝 (∫ t in Ioo 0 T, u t * v t)) := by
  set μ := volume.restrict (Ioo (0 : ℝ) T)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 μ) := Lp.SecondCountableTopology
  have hinner : ∀ (f g : ℝ → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t * g t ∂μ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t h1 h2
    rw [h1, h2]
    simp [mul_comm]
  let f : ℕ → Lp ℝ 2 μ := fun m => (hU m).toLp (U m)
  let x : ℕ → WeakDual ℝ (Lp ℝ 2 μ) := fun m =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (f m))
  have hx : ∀ m, x m ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 √(max C 0) := by
    intro m
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, x]
    rw [StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    have h2 : ‖f m‖ ^ 2 ≤ max C 0 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      exact (le_of_eq (by simp [sq])).trans ((hC m).trans (le_max_left _ _))
    exact Real.le_sqrt_of_sq_le h2
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ 2 μ) 0 √(max C 0) hx
  refine ⟨φ, hφ, _, Lp.memLp ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
    (WeakDual.toStrongDual a)), fun v hv => ?_⟩
  have h1 := ((WeakDual.eval_continuous (hv.toLp v)).tendsto a).comp hlim
  have e1 : ∀ m, ∫ t, U (φ m) t * v t ∂μ = (x ∘ φ) m (hv.toLp v) := by
    intro m
    simp only [Function.comp, x, f]
    rw [← hinner]
    rfl
  have e2 : ∫ t, ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm
      (WeakDual.toStrongDual a) : ℝ → ℝ) t * v t ∂μ = a (hv.toLp v) := by
    have h3 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℝ 2 μ)
      (x := hv.toLp v) (y := WeakDual.toStrongDual a)
    rw [WeakDual.toStrongDual_apply] at h3
    rw [← h3, ← hinner _ _ (Lp.memLp _) hv, Lp.toLp_coeFn]
  simp_rw [e1, e2]
  exact h1

open scoped ContDiff

variable {n : ℕ}

/-! ### Measure-theoretic preliminaries on the cylinder -/

private theorem restrict_cylinder (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    volume.restrict (cylinder Ω T) = (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_restrict]

private theorem isFiniteMeasure_cylinder {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) : IsFiniteMeasure (volume.restrict (cylinder Ω T)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rw [restrict_cylinder]
  infer_instance

private theorem integral_cylinder {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin n) → F}
    (hf : Integrable f (volume.restrict (cylinder Ω T))) :
    ∫ p in cylinder Ω T, f p = ∫ x in Ω, ∫ τ in Ioo 0 T, f (τ, x) := by
  rw [restrict_cylinder] at hf ⊢
  exact integral_prod_symm f hf

/-! ### Partial derivatives of space–time test functions -/

private theorem hasDerivAt_time {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t => φ t x) (fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)) t := by
  have h := (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt t h h2

private theorem hasFDerivAt_space {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (φ t) ((fderiv ℝ (Function.uncurry φ) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) x := by
  have h := (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt
  exact HasFDerivAt.comp x h (hasFDerivAt_prodMk_right t x)

private theorem gradient_space_eq {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (φ t) x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      ((fderiv ℝ (Function.uncurry φ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := by
  rw [gradient, (hasFDerivAt_space hφ t x).fderiv]

private theorem continuous_deriv_time {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => deriv (fun t => φ t p.2) p.1 := by
  have e : (fun p : ℝ × EuclideanSpace ℝ (Fin n) => deriv (fun t => φ t p.2) p.1) =
      fun p => fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    funext p
    exact (hasDerivAt_time hφ p.1 p.2).deriv
  rw [e]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_gradient_space {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => gradient (φ p.1) p.2 := by
  have e : (fun p : ℝ × EuclideanSpace ℝ (Fin n) => gradient (φ p.1) p.2) =
      fun p => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((fderiv ℝ (Function.uncurry φ) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := by
    funext p
    exact gradient_space_eq hφ p.1 p.2
  rw [e]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
    ((hφ.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- A smooth compactly supported space–time function, its time derivative and its spatial
gradient are bounded. -/
private theorem testFunction_bound {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hc : HasCompactSupport (Function.uncurry φ)) :
    ∃ C, ∀ t x, |φ t x| ≤ C ∧ |deriv (fun t => φ t x) t| ≤ C ∧ ‖gradient (φ t) x‖ ≤ C := by
  have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, hC₁⟩ := (h1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  refine ⟨max C₀ (C₁ * ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ + C₁), fun t x =>
    ⟨?_, ?_, ?_⟩⟩
  · exact (hC₀ (t, x)).trans (le_max_left _ _)
  · rw [(hasDerivAt_time h1 t x).deriv]
    refine le_trans ?_ (le_max_right _ _)
    have := (fderiv ℝ (Function.uncurry φ) (t, x)).le_opNorm ((1 : ℝ), 0)
    have h0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ (t, x))
    rw [← Real.norm_eq_abs]
    nlinarith [hC₁ (t, x), norm_nonneg ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))]
  · rw [gradient_space_eq h1, LinearIsometryEquiv.norm_map]
    refine le_trans ?_ (le_max_right _ _)
    have := (fderiv ℝ (Function.uncurry φ) (t, x)).opNorm_comp_le
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    have h2 := ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := ℝ)
      (F := EuclideanSpace ℝ (Fin n))
    have h0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ (t, x))
    nlinarith [hC₁ (t, x), norm_nonneg ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))),
      norm_nonneg (fderiv ℝ (Function.uncurry φ) (t, x)),
      norm_nonneg (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))]

private theorem gradient_const_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (a : ℝ) :
    gradient (fun z => a * f z) x = a • gradient f x := by
  simp only [gradient]
  rw [fderiv_const_mul hf, LinearIsometryEquiv.map_smul]

/-- Integrability of the three parts of the weak form against a test function. -/
private theorem integrable_weak_parts {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → ℝ} {T K : ℝ} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hk : Measurable k) (hkb : ∀ x ∈ Ω, |k x| ≤ K)
    (hc : ContinuousOn c (Icc 0 T)) {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder Ω T)))
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Ω T)))
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ)) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => y p.1 p.2 * deriv (fun t => φ t p.2) p.1)
        (volume.restrict (cylinder Ω T)) ∧
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        k p.2 * inner ℝ (g p.1 p.2) (gradient (φ p.1) p.2)) (volume.restrict (cylinder Ω T)) ∧
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 * y p.1 p.2 * φ p.1 p.2)
        (volume.restrict (cylinder Ω T)) ∧
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => y p.1 p.2 * φ p.1 p.2)
        (volume.restrict (cylinder Ω T)) := by
  have := isFiniteMeasure_cylinder hΩb T
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ.measurableSet
  have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := testFunction_bound hφ hφc
  have hyi : Integrable (Function.uncurry y) (volume.restrict (cylinder Ω T)) :=
    hy.integrable one_le_two
  have hgi : Integrable (Function.uncurry g) (volume.restrict (cylinder Ω T)) :=
    hg.integrable one_le_two
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hcm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1)
      (volume.restrict (cylinder Ω T)) :=
    ((hc.mono Ioo_subset_Icc_self).comp continuous_fst.continuousOn
      (fun p (hp : p ∈ cylinder Ω T) => hp.1)).aestronglyMeasurable hQ
  have hmem : ∀ᵐ p ∂(volume.restrict (cylinder Ω T)), p ∈ cylinder Ω T := ae_restrict_mem hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hyi.mul_bdd (continuous_deriv_time h1).aestronglyMeasurable
      (Eventually.of_forall fun p => (hC p.1 p.2).2.1)
  · refine Integrable.mono' (hgi.norm.const_mul (K * C)) ?_ ?_
    · exact (hk.comp measurable_snd).aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.inner (continuous_gradient_space h1).aestronglyMeasurable)
    · filter_upwards [hmem] with p hp
      rw [norm_mul, Real.norm_eq_abs]
      have h2 := abs_real_inner_le_norm (g p.1 p.2) (gradient (φ p.1) p.2)
      have h3 := hkb p.2 hp.2
      have h4 := (hC p.1 p.2).2.2
      have h5 := norm_nonneg (g p.1 p.2)
      have hK : 0 ≤ K := (abs_nonneg _).trans h3
      calc |k p.2| * ‖inner ℝ (g p.1 p.2) (gradient (φ p.1) p.2)‖
          ≤ K * (‖g p.1 p.2‖ * C) := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h4 h5))
              (abs_nonneg _) hK
        _ = K * C * ‖Function.uncurry g p‖ := by simp [Function.uncurry]; ring
  · have e : (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 * y p.1 p.2 * φ p.1 p.2) =
        fun p => (c p.1 * φ p.1 p.2) * Function.uncurry y p := by
      funext p; simp [Function.uncurry]; ring
    rw [e]
    refine hyi.bdd_mul (c := Cc * C) (hcm.mul hφ.continuous.aestronglyMeasurable) ?_
    filter_upwards [hmem] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hCc p.1 (Ioo_subset_Icc_self hp.1)) (hC p.1 p.2).1 (abs_nonneg _)
      ((abs_nonneg _).trans (hCc p.1 (Ioo_subset_Icc_self hp.1)))
  · exact hyi.mul_bdd hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => (hC p.1 p.2).1)

/-- Dominated convergence for integrands `a · fⱼ` with `a` integrable and `fⱼ` uniformly bounded. -/
private theorem tendsto_integral_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} (ha : Integrable a μ) {f : ℕ → α → ℝ} {F : α → ℝ} {B : ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hb : ∀ j, ∀ᵐ x ∂μ, |f j x| ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (F x))) :
    Tendsto (fun j => ∫ x, a x * f j x ∂μ) atTop (𝓝 (∫ x, a x * F x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => B * |a x|)
    (fun j => ha.aestronglyMeasurable.mul (hf j)) (ha.abs.const_mul B) (fun j => ?_) ?_
  · filter_upwards [hb j] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · filter_upwards [hlim] with x hx
    exact hx.const_mul _

/-! ### Multiplying a weak solution by a function of time -/

/-- A smooth function `P` with `P 0 = 1`, uniformly within `δ T` of a `C¹` function `β` with
`β 0 = 1` on `[0, T]`, whose derivative is within `δ` of `β'` there. -/
private theorem exists_smooth_approx {T : ℝ} {β β' : ℝ → ℝ}
    (hβ : ∀ t, HasDerivAt β (β' t) t) (hβ' : Continuous β') (hβ0 : β 0 = 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ P 0 = 1 ∧
      ∀ t ∈ Icc 0 T, |P t - β t| ≤ δ * T ∧ |deriv P t - β' t| ≤ δ := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 T β' hβ'.continuousOn δ hδ
  have hqc : ContDiff ℝ ∞ (fun t => q.eval t) := by
    have e : (fun t => q.eval t) =
        fun t => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i :=
      funext fun t => q.eval_eq_sum_range t
    rw [e]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  set P : ℝ → ℝ := fun t => 1 + ∫ τ in (0 : ℝ)..t, q.eval τ with hPdef
  have hPd : ∀ t, HasDerivAt P (q.eval t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hqc.continuous.intervalIntegrable _ _)
      (hqc.continuous.stronglyMeasurableAtFilter _ _) hqc.continuous.continuousAt).const_add 1
  have hderiv : deriv P = fun t => q.eval t := funext fun t => (hPd t).deriv
  refine ⟨P, ?_, by simp [P], fun t ht => ⟨?_, ?_⟩⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hPd t).differentiableAt, by rw [hderiv]; exact hqc⟩
  · have hβt : β t = 1 + ∫ τ in (0 : ℝ)..t, β' τ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hβ x)
        (hβ'.intervalIntegrable _ _), hβ0]
      ring
    have e : P t - β t = ∫ τ in (0 : ℝ)..t, (q.eval τ - β' τ) := by
      rw [hβt, intervalIntegral.integral_sub (hqc.continuous.intervalIntegrable _ _)
        (hβ'.intervalIntegrable _ _)]
      simp only [P]
      ring
    rw [e]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := δ)
      (f := fun τ => q.eval τ - β' τ) (fun τ hτ => by
        rw [uIoc_of_le ht.1] at hτ
        exact (hq τ ⟨hτ.1.le, hτ.2.trans ht.2⟩).le)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left ht.2 hδ.le)
  · rw [hderiv]
    exact (hq t ht).le

/-- Two-term dominated convergence for integrands `a · fⱼ + b · gⱼ`. -/
private theorem tendsto_integral_mul_bdd₂ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) {f g : ℕ → α → ℝ} {F G : α → ℝ}
    {B : ℝ} (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : ∀ j, AEStronglyMeasurable (g j) μ)
    (hfb : ∀ j, ∀ᵐ x ∂μ, |f j x| ≤ B) (hgb : ∀ j, ∀ᵐ x ∂μ, |g j x| ≤ B)
    (hflim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (F x)))
    (hglim : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (G x))) :
    Tendsto (fun j => ∫ x, (a x * f j x + b x * g j x) ∂μ) atTop
      (𝓝 (∫ x, (a x * F x + b x * G x) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => B * |a x| + B * |b x|)
    (fun j => (ha.aestronglyMeasurable.mul (hf j)).add (hb.aestronglyMeasurable.mul (hg j)))
    ((ha.abs.const_mul B).add (hb.abs.const_mul B)) (fun j => ?_) ?_
  · filter_upwards [hfb j, hgb j] with x hx hy
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_comm |a x|, mul_comm |b x|]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
  · filter_upwards [hflim, hglim] with x hx hy
    exact (hx.const_mul _).add (hy.const_mul _)

private theorem tendsto_of_abs_sub_le {u : ℕ → ℝ} {L C : ℝ}
    (h : ∀ j : ℕ, |u j - L| ≤ 1 / ((j : ℝ) + 1) * C) : Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => h j) ?_
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C

/-- **Weak identity of a time-rescaled solution.** If `(y, g)` satisfies the weak form with
coefficient `c`, then for a `C¹` function `β` with `β 0 = 1` the pair `(β y, β g)` satisfies it with
coefficient `c + β' / β`, written multiplicatively. -/
private theorem weak_identity_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {T K : ℝ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hk : Measurable k)
    (hkb : ∀ x ∈ Ω, |k x| ≤ K) (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder Ω T)))
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Ω T)))
    (H : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(y p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
          k p.2 * inner ℝ (g p.1 p.2) (gradient (φ p.1) p.2) - c p.1 * y p.1 p.2 * φ p.1 p.2) =
        ∫ x in Ω, y₀ x * φ 0 x)
    {β β' : ℝ → ℝ} (hβ : ∀ t, HasDerivAt β (β' t) t) (hβ' : Continuous β') (hβ0 : β 0 = 1)
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsTestFunction (Iio T ×ˢ Ω) φ) :
    ∫ p in cylinder Ω T, (-(β p.1 * y p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
        k p.2 * inner ℝ (β p.1 • g p.1 p.2) (gradient (φ p.1) p.2) -
        (c p.1 * β p.1 + β' p.1) * y p.1 p.2 * φ p.1 p.2) =
      ∫ x in Ω, y₀ x * φ 0 x := by
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ.measurableSet
  have hmem := ae_restrict_mem (μ := volume) hQ
  have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by exact_mod_cast le_top)
  obtain ⟨i1, i2, i3, i4⟩ := integrable_weak_parts hΩ hΩb hk hkb hc hy hg hφ.1 hφ.2.1
  set a : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
    -(y p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
      k p.2 * inner ℝ (g p.1 p.2) (gradient (φ p.1) p.2) - c p.1 * y p.1 p.2 * φ p.1 p.2
    with ha_def
  set b : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => -(y p.1 p.2 * φ p.1 p.2) with hb_def
  have ha : Integrable a (volume.restrict (cylinder Ω T)) := (i1.neg.add i2).sub i3
  have hb : Integrable b (volume.restrict (cylinder Ω T)) := i4.neg
  have hP : ∀ j : ℕ, ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ P 0 = 1 ∧
      ∀ t ∈ Icc 0 T, |P t - β t| ≤ 1 / ((j : ℝ) + 1) * T ∧
        |deriv P t - β' t| ≤ 1 / ((j : ℝ) + 1) :=
    fun j => exists_smooth_approx hβ hβ' hβ0 (by positivity)
  choose P hPs hP0 hPb using hP
  have hj : ∀ j, ∫ p in cylinder Ω T, (a p * P j p.1 + b p * deriv (P j) p.1) =
      ∫ x in Ω, y₀ x * φ 0 x := by
    intro j
    have hψ : IsTestFunction (Iio T ×ˢ Ω) (fun t x => P j t * φ t x) :=
      ⟨((hPs j).comp contDiff_fst).mul hφ.1, HasCompactSupport.mul_left hφ.2.1,
        tsupport_mul_subset_right.trans hφ.2.2⟩
    have hH := H _ hψ
    simp only [hP0 j, one_mul] at hH
    rw [← hH]
    refine setIntegral_congr_fun hQ (fun p _ => ?_)
    have hd : deriv (fun t => P j t * φ t p.2) p.1 =
        deriv (P j) p.1 * φ p.1 p.2 + P j p.1 * deriv (fun t => φ t p.2) p.1 := by
      have h2 := (((hPs j).differentiable (by simp)) p.1).hasDerivAt.fun_mul
        (hasDerivAt_time h1 p.1 p.2)
      rw [h2.deriv, (hasDerivAt_time h1 p.1 p.2).deriv]
    have hgr : gradient (fun x => P j p.1 * φ p.1 x) p.2 = P j p.1 • gradient (φ p.1) p.2 :=
      gradient_const_mul (hasFDerivAt_space h1 p.1 p.2).differentiableAt _
    simp only [a, b, hd, hgr, real_inner_smul_right]
    ring
  obtain ⟨Bβ, hBβ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((fun t _ => (hβ t).continuousAt.continuousWithinAt) : ContinuousOn β (Icc 0 T))
  obtain ⟨Bβ', hBβ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hβ'.continuousOn : ContinuousOn β' (Icc 0 T))
  have hinv : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hlim := tendsto_integral_mul_bdd₂ (B := max (Bβ + T) (Bβ' + 1)) ha hb
    (f := fun j p => P j p.1) (g := fun j p => deriv (P j) p.1) (F := fun p => β p.1)
    (G := fun p => β' p.1)
    (fun j => ((hPs j).continuous.comp continuous_fst).aestronglyMeasurable)
    (fun j => (((hPs j).continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable)
    (fun j => by
      filter_upwards [hmem] with p hp
      have ht : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp.1
      have h3 := (hPb j p.1 ht).1
      have h4 := hBβ p.1 ht
      rw [Real.norm_eq_abs] at h4
      have h5 := mul_le_mul_of_nonneg_right (hinv j) hT
      refine le_trans ?_ (le_max_left _ _)
      calc |P j p.1| = |(P j p.1 - β p.1) + β p.1| := by ring_nf
        _ ≤ |P j p.1 - β p.1| + |β p.1| := abs_add_le _ _
        _ ≤ Bβ + T := by linarith)
    (fun j => by
      filter_upwards [hmem] with p hp
      have ht : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp.1
      have h3 := (hPb j p.1 ht).2
      have h4 := hBβ' p.1 ht
      rw [Real.norm_eq_abs] at h4
      refine le_trans ?_ (le_max_right _ _)
      calc |deriv (P j) p.1| = |(deriv (P j) p.1 - β' p.1) + β' p.1| := by ring_nf
        _ ≤ |deriv (P j) p.1 - β' p.1| + |β' p.1| := abs_add_le _ _
        _ ≤ Bβ' + 1 := by linarith [hinv j])
    (by
      filter_upwards [hmem] with p hp
      exact tendsto_of_abs_sub_le (C := T) fun j =>
        (hPb j p.1 (Ioo_subset_Icc_self hp.1)).1)
    (by
      filter_upwards [hmem] with p hp
      exact tendsto_of_abs_sub_le (C := 1) fun j => by
        simpa using (hPb j p.1 (Ioo_subset_Icc_self hp.1)).2)
  simp only [hj] at hlim
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← heq]
  refine setIntegral_congr_fun hQ (fun p _ => ?_)
  simp only [a, b, real_inner_smul_left]
  ring

private theorem polynomial_contDiff (q : Polynomial ℝ) : ContDiff ℝ ∞ (fun t => q.eval t) := by
  have e : (fun t => q.eval t) =
      fun t => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * t ^ i :=
    funext fun t => q.eval_eq_sum_range t
  rw [e]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

/-- Square integrability of a test function and its gradient on the cylinder. -/
private theorem memLp_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩb : Bornology.IsBounded Ω) {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hφc : HasCompactSupport (Function.uncurry φ)) :
    MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => φ p.1 p.2) 2
        (volume.restrict (cylinder Ω T)) ∧
      MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin n) => gradient (φ p.1) p.2) 2
        (volume.restrict (cylinder Ω T)) := by
  have := isFiniteMeasure_cylinder hΩb T
  have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := testFunction_bound hφ hφc
  exact ⟨MemLp.of_bound hφ.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa using (hC p.1 p.2).1),
    MemLp.of_bound (continuous_gradient_space h1).aestronglyMeasurable C
      (Eventually.of_forall fun p => (hC p.1 p.2).2.2)⟩

/-- **Energy class of a time-rescaled pair.** Multiplying an energy-class pair by a continuous
function of time keeps it in the energy class. -/
private theorem energy_mul {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsDirichletEnergy Ω T y g) {β : ℝ → ℝ} (hβ : Continuous β) :
    IsDirichletEnergy Ω T (fun t x => β t * y t x) (fun t x => β t • g t x) := by
  have := isFiniteMeasure_cylinder hΩb T
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ.measurableSet
  have hmem := ae_restrict_mem (μ := volume) hQ
  obtain ⟨hy, hg, φ, hφ, hlim⟩ := hE
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.continuousOn (s := Icc 0 T))
  have hβm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => β p.1)
      (volume.restrict (cylinder Ω T)) := (hβ.comp continuous_fst).aestronglyMeasurable
  have hBp : ∀ᵐ p ∂(volume.restrict (cylinder Ω T)), |β p.1| ≤ B := by
    filter_upwards [hmem] with p hp
    simpa using hB p.1 (Ioo_subset_Icc_self hp.1)
  refine ⟨?_, ?_, ?_⟩
  · refine hy.of_le_mul (c := B) (hβm.mul hy.aestronglyMeasurable) ?_
    filter_upwards [hBp] with p hp
    simp only [Function.uncurry, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  · refine hg.of_le_mul (c := B) (hβm.smul hg.aestronglyMeasurable) ?_
    filter_upwards [hBp] with p hp
    simp only [Function.uncurry, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  choose q hq using fun j : ℕ =>
    exists_polynomial_near_of_continuousOn 0 T β hβ.continuousOn (1 / ((j : ℝ) + 1))
      (by positivity)
  refine ⟨fun j t x => (q j).eval t * φ j t x, fun j =>
    ⟨((polynomial_contDiff (q j)).comp contDiff_fst).mul (hφ j).1,
      HasCompactSupport.mul_left (hφ j).2.1, tsupport_mul_subset_right.trans (hφ j).2.2⟩, ?_⟩
  have hinv : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  set e : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun j p =>
    (φ j p.1 p.2 - y p.1 p.2) ^ 2 + ‖gradient (φ j p.1) p.2 - g p.1 p.2‖ ^ 2 with he
  set Z : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => y p.1 p.2 ^ 2 + ‖g p.1 p.2‖ ^ 2 with hZ
  have hei : ∀ j, Integrable (e j) (volume.restrict (cylinder Ω T)) := by
    intro j
    obtain ⟨m1, m2⟩ := memLp_testFunction (T := T) hΩb (hφ j).1 (hφ j).2.1
    have a1 := (m1.sub hy).integrable_sq
    have a2 := (memLp_two_iff_integrable_sq_norm (m2.sub hg).aestronglyMeasurable).1 (m2.sub hg)
    exact a1.add a2
  have hZi : Integrable Z (volume.restrict (cylinder Ω T)) :=
    hy.integrable_sq.add ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun j => 2 * (B + 1) ^ 2 * (∫ p in cylinder Ω T, e j p) +
      2 * (1 / ((j : ℝ) + 1)) ^ 2 * ∫ p in cylinder Ω T, Z p) ?_
    (fun j => by dsimp only; exact integral_nonneg fun p => by positivity) (fun j => ?_)
  · have h1 : Tendsto (fun j : ℕ => (2 : ℝ) * (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (2 : ℝ)
    simpa using (hlim.const_mul (2 * (B + 1) ^ 2)).add (h1.mul_const (∫ p in cylinder Ω T, Z p))
  · dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hei j).const_mul _)
      (hZi.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity)
      (((hei j).const_mul _).add (hZi.const_mul _)) ?_
    filter_upwards [hmem] with p hp
    have h1 : ContDiff ℝ 1 (Function.uncurry (φ j)) := (hφ j).1.of_le (by exact_mod_cast le_top)
    have hgr : gradient (fun x => (q j).eval p.1 * φ j p.1 x) p.2 =
        (q j).eval p.1 • gradient (φ j p.1) p.2 :=
      gradient_const_mul (hasFDerivAt_space h1 p.1 p.2).differentiableAt _
    simp only [hgr, e, Z]
    have ht : p.1 ∈ Icc 0 T := Ioo_subset_Icc_self hp.1
    have hd := (hq j p.1 ht).le
    have hb : |β p.1| ≤ B := by simpa using hB p.1 ht
    set P := (q j).eval p.1
    set b := β p.1
    set ε := 1 / ((j : ℝ) + 1)
    have hε : 0 ≤ ε := by positivity
    have hP : |P| ≤ B + 1 := by
      calc |P| = |(P - b) + b| := by ring_nf
        _ ≤ |P - b| + |b| := abs_add_le _ _
        _ ≤ B + 1 := by linarith [hinv j]
    have hP2 : P ^ 2 ≤ (B + 1) ^ 2 := by
      rw [← sq_abs P]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
    have hd2 : (P - b) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (P - b)]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have s1 : (P * φ j p.1 p.2 - b * y p.1 p.2) ^ 2 ≤
        2 * (B + 1) ^ 2 * (φ j p.1 p.2 - y p.1 p.2) ^ 2 + 2 * ε ^ 2 * y p.1 p.2 ^ 2 := by
      have : P * φ j p.1 p.2 - b * y p.1 p.2 =
          P * (φ j p.1 p.2 - y p.1 p.2) + (P - b) * y p.1 p.2 := by ring
      rw [this]
      nlinarith [sq_nonneg (P * (φ j p.1 p.2 - y p.1 p.2) - (P - b) * y p.1 p.2),
        mul_le_mul_of_nonneg_right hP2 (sq_nonneg (φ j p.1 p.2 - y p.1 p.2)),
        mul_le_mul_of_nonneg_right hd2 (sq_nonneg (y p.1 p.2))]
    have s2 : ‖P • gradient (φ j p.1) p.2 - b • g p.1 p.2‖ ^ 2 ≤
        2 * (B + 1) ^ 2 * ‖gradient (φ j p.1) p.2 - g p.1 p.2‖ ^ 2 +
          2 * ε ^ 2 * ‖g p.1 p.2‖ ^ 2 := by
      have : P • gradient (φ j p.1) p.2 - b • g p.1 p.2 =
          P • (gradient (φ j p.1) p.2 - g p.1 p.2) + (P - b) • g p.1 p.2 := by
        rw [smul_sub, sub_smul]; abel
      rw [this]
      have hn := norm_add_le (P • (gradient (φ j p.1) p.2 - g p.1 p.2)) ((P - b) • g p.1 p.2)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at hn
      set u := ‖gradient (φ j p.1) p.2 - g p.1 p.2‖
      set v := ‖g p.1 p.2‖
      have hu : 0 ≤ u := norm_nonneg _
      have hv : 0 ≤ v := norm_nonneg _
      have hN := norm_nonneg (P • (gradient (φ j p.1) p.2 - g p.1 p.2) + (P - b) • g p.1 p.2)
      have h2 : ‖P • (gradient (φ j p.1) p.2 - g p.1 p.2) + (P - b) • g p.1 p.2‖ ^ 2 ≤
          (|P| * u + |P - b| * v) ^ 2 := pow_le_pow_left₀ hN hn 2
      have hP2' : |P| ^ 2 ≤ (B + 1) ^ 2 := by rw [sq_abs]; exact hP2
      have hd2' : |P - b| ^ 2 ≤ ε ^ 2 := by rw [sq_abs]; exact hd2
      nlinarith [sq_nonneg (|P| * u - |P - b| * v), mul_le_mul_of_nonneg_right hP2' (sq_nonneg u),
        mul_le_mul_of_nonneg_right hd2' (sq_nonneg v)]
    linarith

/-- **Rescaled weak solutions.** If `(y, g)` is a weak solution with coefficient `c` and `β` is a
`C¹` function of time with `β 0 = 1`, then `(β y, β g)` is a weak solution with any coefficient
`c'` such that `c' β = c β + β'` on `(0, T)`. -/
private theorem isWeakSolution_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {T K : ℝ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hk : Measurable k)
    (hkb : ∀ x ∈ Ω, |k x| ≤ K) (hT : 0 ≤ T) (hc : ContinuousOn c (Icc 0 T))
    {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : IsWeakSolution Ω k c y₀ T y g) {β β' : ℝ → ℝ} (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hβ' : Continuous β') (hβ0 : β 0 = 1) {c' : ℝ → ℝ}
    (hc' : ∀ t ∈ Ioo 0 T, c' t * β t = c t * β t + β' t) :
    IsWeakSolution Ω k c' y₀ T (fun t x => β t * y t x) (fun t x => β t • g t x) := by
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ.measurableSet
  refine ⟨energy_mul hΩ hΩb h.1 (continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt),
    fun φ hφ => ?_⟩
  rw [← weak_identity_mul hΩ hΩb hk hkb hT hc h.1.1 h.1.2.1 h.2 hβ hβ' hβ0 hφ]
  refine setIntegral_congr_fun hQ (fun p hp => ?_)
  have := hc' p.1 hp.1
  simp only
  linear_combination (-(y p.1 p.2 * φ p.1 p.2)) * this

/-! ### Cauchy–Schwarz and time averages -/

private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + 2 * (∫ x, f x * g x ∂μ) * s +
      ∫ x, g x ^ 2 ∂μ := by
    intro s
    have e : (∫ x, f x ^ 2 ∂μ) * (s * s) + 2 * (∫ x, f x * g x ∂μ) * s + ∫ x, g x ^ 2 ∂μ =
        ∫ x, (s * f x + g x) ^ 2 ∂μ := by
      have : (fun x => (s * f x + g x) ^ 2) =
          fun x => (s * s) * f x ^ 2 + (2 * s) * (f x * g x) + g x ^ 2 := by
        funext x; ring
      rw [this, integral_add (f := fun x => s * s * f x ^ 2 + 2 * s * (f x * g x))
        ((hf.const_mul _).add (hfg.const_mul _)) hg,
        integral_add (f := fun x => s * s * f x ^ 2) (hf.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun x => sq_nonneg _
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith [this]

/-- **Time averages in `L²`.** For `F ∈ L²(Q)` and a bounded continuous weight `θ`, the time
average `x ↦ ∫_{(0, T)} θ(τ) F(τ, x) dτ` is in `L²(Ω)`, with
`∫_Ω ‖∫ θ F‖² ≤ (∫_{(0, T)} θ²) ∫_Q ‖F‖²`. -/
private theorem timeAverage_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩb : Bornology.IsBounded Ω) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × EuclideanSpace ℝ (Fin n) → V} (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    {θ : ℝ → ℝ} (hθ : Continuous θ) {C : ℝ} (hθC : ∀ t, |θ t| ≤ C) :
    MemLp (fun x => ∫ τ in Ioo 0 T, θ τ • F (τ, x)) 2 (volume.restrict Ω) ∧
      ∫ x in Ω, ‖∫ τ in Ioo 0 T, θ τ • F (τ, x)‖ ^ 2 ≤
        (∫ τ in Ioo 0 T, θ τ ^ 2) * ∫ p in cylinder Ω T, ‖F p‖ ^ 2 := by
  have := isFiniteMeasure_cylinder hΩb T
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hF2 : Integrable (fun p => ‖F p‖ ^ 2) (volume.restrict (cylinder Ω T)) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hFi : Integrable F (volume.restrict (cylinder Ω T)) := hF.integrable one_le_two
  rw [restrict_cylinder] at hF hF2 hFi
  have hθ2 : Integrable (fun τ => θ τ ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    MemLp.integrable_sq (MemLp.of_bound hθ.aestronglyMeasurable C
      (Eventually.of_forall fun t => by simpa using hθC t))
  -- measurability of the average
  have hmeas : AEStronglyMeasurable (fun x => ∫ τ in Ioo 0 T, θ τ • F (τ, x))
      (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ => θ z.2 • F z.swap)
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) :=
      (hθ.comp continuous_snd).aestronglyMeasurable.smul hF.aestronglyMeasurable.prod_swap
    exact h1.integral_prod_right'
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ᵐ x ∂(volume.restrict Ω), ‖∫ τ in Ioo 0 T, θ τ • F (τ, x)‖ ^ 2 ≤
      (∫ τ in Ioo 0 T, θ τ ^ 2) * ∫ τ in Ioo 0 T, ‖F (τ, x)‖ ^ 2 := by
    filter_upwards [hF2.prod_left_ae, hFi.prod_left_ae] with x hx hx'
    have hFx : MemLp (fun τ => F (τ, x)) 2 (volume.restrict (Ioo 0 T)) :=
      (memLp_two_iff_integrable_sq_norm hx'.aestronglyMeasurable).2 hx
    · have hi : Integrable (fun τ => |θ τ| * ‖F (τ, x)‖) (volume.restrict (Ioo 0 T)) :=
        (hFx.integrable one_le_two).norm.bdd_mul hθ.abs.aestronglyMeasurable
          (Eventually.of_forall fun t => by simpa using hθC t)
      have h1 : ‖∫ τ in Ioo 0 T, θ τ • F (τ, x)‖ ≤ ∫ τ in Ioo 0 T, |θ τ| * ‖F (τ, x)‖ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1; funext τ; rw [norm_smul, Real.norm_eq_abs]
      have h2 := sq_integral_mul_le (μ := volume.restrict (Ioo 0 T)) (f := fun τ => |θ τ|)
        (g := fun τ => ‖F (τ, x)‖) (by simpa using hθ2) hx hi
      simp only [sq_abs] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hbound : Integrable (fun x => (∫ τ in Ioo 0 T, θ τ ^ 2) * ∫ τ in Ioo 0 T, ‖F (τ, x)‖ ^ 2)
      (volume.restrict Ω) := hF2.integral_prod_right.const_mul _
  refine ⟨?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq_norm hmeas).2 (hbound.mono' (hmeas.norm.pow 2) ?_)
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hx
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hbound
      hpt).trans (le_of_eq ?_)
    rw [integral_const_mul, ← integral_prod_symm _ hF2, restrict_cylinder]

/-! ### Uniqueness of weak solutions -/

/-- For a test function `φ` supported in `ℝ × Ω` and a smooth compactly supported weight `θ`
supported before `T`, the time average `B(x) = ∫_{(0, T)} θ φ(·, x)` is smooth with gradient
`∫_{(0, T)} θ ∇ₓφ(·, x)`, and `θ(t) B(x)` is a test function supported in `(-∞, T) × Ω`. -/
private theorem testFunction_timeAverage {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Iio T)
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsTestFunction (univ ×ˢ Ω) φ) :
    IsTestFunction (Iio T ×ˢ Ω) (fun t x => θ t * ∫ τ in Ioo 0 T, θ τ * φ τ x) ∧
      ContDiff ℝ ∞ (fun x => ∫ τ in Ioo 0 T, θ τ * φ τ x) ∧
      ∀ x, gradient (fun x => ∫ τ in Ioo 0 T, θ τ * φ τ x) x =
        ∫ τ in Ioo 0 T, θ τ • gradient (φ τ) x := by
  set B : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∫ τ in Ioo 0 T, θ τ * φ τ x with hB
  have hsm : ContDiff ℝ ∞ (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ) =>
      θ τ * φ τ x) :=
    (hθ.comp contDiff_snd).mul (hφ.1.comp (contDiff_snd.prodMk contDiff_fst))
  have hBs : ContDiff ℝ ∞ B :=
    ContDiff.parametric_integral (μ := volume) (n := ⊤) isCompact_Icc Ioo_subset_Icc_self
      measure_Ioo_lt_top.ne hsm
  have hfin : volume (Ioo (0 : ℝ) T) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hgrad : ∀ x, gradient B x = ∫ τ in Ioo 0 T, θ τ • gradient (φ τ) x := by
    intro x
    have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := univ) (x₀ := x)
      Filter.univ_mem isCompact_Icc hfin Ioo_subset_Icc_self
      ((hsm.of_le (by exact_mod_cast le_top)).contDiffOn)
    have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hφ.1.of_le (by exact_mod_cast le_top)
    have hc := ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict (Ioo 0 T))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv)
      (fun τ => fderiv ℝ (fun x => θ τ * φ τ x) x)
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc
    rw [gradient, hd.fderiv, ← hc]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only
    rw [fderiv_const_mul (hasFDerivAt_space h1 τ x).differentiableAt, LinearIsometryEquiv.map_smul,
      gradient]
  -- the spatial support of `B`
  set K : Set (EuclideanSpace ℝ (Fin n)) := Prod.snd '' tsupport (Function.uncurry φ) with hK
  have hKc : IsCompact K := hφ.2.1.isCompact.image continuous_snd
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hφ.2.2 hp).2
  have hBK : ∀ x ∉ K, B x = 0 := by
    intro x hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)
    have : φ τ x = 0 := by
      by_contra h
      exact hx ⟨(τ, x), subset_tsupport _ h, rfl⟩
    simp [this]
  have hsupp : Function.support (Function.uncurry fun t x => θ t * B x) ⊆ tsupport θ ×ˢ K := by
    intro p hp
    simp only [Function.mem_support, Function.uncurry, ne_eq, mul_eq_zero, not_or] at hp
    refine ⟨subset_tsupport _ hp.1, ?_⟩
    by_contra h
    exact hp.2 (hBK p.2 h)
  refine ⟨⟨(hθ.comp contDiff_fst).mul (hBs.comp contDiff_snd), ?_, ?_⟩, hBs, hgrad⟩
  · exact HasCompactSupport.intro (hθc.isCompact.prod hKc) fun p hp => by
      by_contra h
      exact hp (hsupp h)
  · exact (closure_minimal hsupp (hθc.isCompact.prod hKc).isClosed).trans (prod_mono hθT hKΩ)

/-- **The tested identity in time-averaged form.** Testing the homogeneous weak form with
`θ(t) ∫_{(0, T)} θ φ(·, x)` gives
`∫_Ω (∫ θ' w) (∫ θ φ) = ∫_Ω k ⟨∫ θ η, ∫ θ ∇ₓφ⟩`. -/
private theorem identity_timeAverage {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {T K : ℝ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : Measurable k) (hkb : ∀ x ∈ Ω, |k x| ≤ K) {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hw : MemLp (Function.uncurry w) 2 (volume.restrict (cylinder Ω T)))
    (hη : MemLp (Function.uncurry η) 2 (volume.restrict (cylinder Ω T)))
    (hW : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(w p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
        k p.2 * inner ℝ (η p.1 p.2) (gradient (φ p.1) p.2)) = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Iio T)
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsTestFunction (univ ×ˢ Ω) φ) :
    ∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * (∫ τ in Ioo 0 T, θ τ * φ τ x) =
      ∫ x in Ω, k x * inner ℝ (∫ τ in Ioo 0 T, θ τ • η τ x)
        (∫ τ in Ioo 0 T, θ τ • gradient (φ τ) x) := by
  obtain ⟨hΦ, hBs, hgrad⟩ := testFunction_timeAverage hθ hθc hθT hφ
  have hd : ∀ t x, deriv (fun t => θ t * ∫ τ in Ioo 0 T, θ τ * φ τ x) t =
      deriv θ t * ∫ τ in Ioo 0 T, θ τ * φ τ x := fun t x =>
    ((hθ.differentiable (by simp) t).hasDerivAt.mul_const _).deriv
  have hg : ∀ t x, gradient (fun x => θ t * ∫ τ in Ioo 0 T, θ τ * φ τ x) x =
      θ t • ∫ τ in Ioo 0 T, θ τ • gradient (φ τ) x := fun t x => by
    rw [gradient_const_mul ((hBs.differentiable (by simp)) x) (θ t), hgrad]
  obtain ⟨i1, i2, -, -⟩ := integrable_weak_parts (c := fun _ => 0) hΩ hΩb hk hkb
    continuousOn_const hw hη hΦ.1 hΦ.2.1
  have hid := hW _ hΦ
  simp only [hd, hg] at hid i1 i2
  have hadd := integral_add i1.neg i2
  simp only [Pi.neg_apply] at hadd
  rw [hadd, integral_neg, neg_add_eq_zero] at hid
  rw [integral_cylinder i1, integral_cylinder i2] at hid
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have := isFiniteMeasure_cylinder hΩb T
  have hηi : Integrable (Function.uncurry η) (volume.restrict (cylinder Ω T)) :=
    hη.integrable one_le_two
  rw [restrict_cylinder] at hηi
  convert hid using 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_mul_const]
    congr 1
    funext τ
    ring
  · refine integral_congr_ae ?_
    filter_upwards [hηi.prod_left_ae] with x hx
    have hθη : Integrable (fun τ => θ τ • η τ x) (volume.restrict (Ioo 0 T)) :=
      hx.bdd_smul Cθ hθ.continuous.aestronglyMeasurable (Eventually.of_forall fun t => hCθ t)
    set G := ∫ τ in Ioo 0 T, θ τ • gradient (φ τ) x
    have e : (fun τ => k x * inner ℝ (η τ x) (θ τ • G)) =
        fun τ => k x * inner ℝ G (θ τ • η τ x) := by
      funext τ
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    rw [e, integral_const_mul, integral_inner hθη, real_inner_comm]

private theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_integral_mul_le hf.integrable_sq hg.integrable_sq
    (hf.integrable_mul hg))

/-- The difference of two time averages is the time average of the difference. -/
private theorem timeAverage_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩb : Bornology.IsBounded Ω) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : ℝ × EuclideanSpace ℝ (Fin n) → V} (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (hG : MemLp G 2 (volume.restrict (cylinder Ω T))) {θ : ℝ → ℝ} (hθ : Continuous θ) {C : ℝ}
    (hθC : ∀ t, |θ t| ≤ C) :
    (fun x => (∫ τ in Ioo 0 T, θ τ • F (τ, x)) - ∫ τ in Ioo 0 T, θ τ • G (τ, x))
      =ᵐ[volume.restrict Ω] fun x => ∫ τ in Ioo 0 T, θ τ • (F (τ, x) - G (τ, x)) := by
  have := isFiniteMeasure_cylinder hΩb T
  have hFi : Integrable F (volume.restrict (cylinder Ω T)) := hF.integrable one_le_two
  have hGi : Integrable G (volume.restrict (cylinder Ω T)) := hG.integrable one_le_two
  rw [restrict_cylinder] at hFi hGi
  filter_upwards [hFi.prod_left_ae, hGi.prod_left_ae] with x hx hy
  rw [← integral_sub (f := fun τ => θ τ • F (τ, x)) (g := fun τ => θ τ • G (τ, x))
    (hx.bdd_smul C hθ.aestronglyMeasurable (Eventually.of_forall fun t => by
      simpa using hθC t))
    (hy.bdd_smul C hθ.aestronglyMeasurable (Eventually.of_forall fun t => by simpa using hθC t))]
  congr 1
  funext τ
  rw [smul_sub]

/-- **The energy inequality behind uniqueness.** For a homogeneous energy-class weak solution
`(w, η)` with `k ≥ 0` and a smooth weight `θ` supported before `T`,
`∫_Ω (∫ θ' w) (∫ θ w) ≥ 0`. -/
private theorem key_inequality {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {T K : ℝ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : Measurable k) (hk0 : ∀ x ∈ Ω, 0 ≤ k x) (hkK : ∀ x ∈ Ω, k x ≤ K) (hK0 : 0 ≤ K)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsDirichletEnergy Ω T w η)
    (hW : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(w p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
        k p.2 * inner ℝ (η p.1 p.2) (gradient (φ p.1) p.2)) = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Iio T) :
    0 ≤ ∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * ∫ τ in Ioo 0 T, θ τ * w τ x := by
  have := isFiniteMeasure_cylinder hΩb T
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hmemΩ := ae_restrict_mem (μ := volume) hΩ.measurableSet
  have hkb : ∀ x ∈ Ω, |k x| ≤ K := fun x hx => by
    rw [abs_of_nonneg (hk0 x hx)]; exact hkK x hx
  have hW' := hW
  obtain ⟨hw, hη, φ, hφ, hlim⟩ := hE
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hθ'c : Continuous (deriv θ) := hθ.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨Cθ', hCθ'⟩ := hθ'c.bounded_above_of_compact_support hθc.deriv
  have hCθa : ∀ t, |θ t| ≤ Cθ := fun t => by simpa using hCθ t
  have hCθ'a : ∀ t, |deriv θ t| ≤ Cθ' := fun t => by simpa using hCθ' t
  set Θ := ∫ τ in Ioo 0 T, θ τ ^ 2 with hΘ
  have hΘ0 : 0 ≤ Θ := integral_nonneg fun _ => sq_nonneg _
  -- the averages of the solution
  have hA : MemLp (fun x => ∫ τ in Ioo 0 T, deriv θ τ * w τ x) 2 (volume.restrict Ω) :=
    (timeAverage_memLp hΩb (F := Function.uncurry w) hw hθ'c hCθ'a).1
  have hB : MemLp (fun x => ∫ τ in Ioo 0 T, θ τ * w τ x) 2 (volume.restrict Ω) :=
    (timeAverage_memLp hΩb (F := Function.uncurry w) hw hθ.continuous hCθa).1
  have hH : MemLp (fun x => ∫ τ in Ioo 0 T, θ τ • η τ x) 2 (volume.restrict Ω) :=
    (timeAverage_memLp hΩb (F := Function.uncurry η) hη hθ.continuous hCθa).1
  -- convergence of the approximants
  have hφm := fun m => memLp_testFunction (T := T) hΩb (hφ m).1 (hφ m).2.1
  have hd1 : ∀ m, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (φ m p.1 p.2 - w p.1 p.2) ^ 2) (volume.restrict (cylinder Ω T)) :=
    fun m => ((hφm m).1.sub hw).integrable_sq
  have hd2 : ∀ m, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) (volume.restrict (cylinder Ω T)) :=
    fun m => (memLp_two_iff_integrable_sq_norm ((hφm m).2.sub hη).aestronglyMeasurable).1
      ((hφm m).2.sub hη)
  have hc1 : Tendsto (fun m => ∫ p in cylinder Ω T, (φ m p.1 p.2 - w p.1 p.2) ^ 2) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_) hlim
    exact integral_mono (hd1 m) ((hd1 m).add (hd2 m)) fun p => le_add_of_nonneg_right
      (sq_nonneg _)
  have hc2 : Tendsto (fun m => ∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun _ => sq_nonneg _) (fun m => ?_) hlim
    exact integral_mono (hd2 m) ((hd1 m).add (hd2 m)) fun p => le_add_of_nonneg_left
      (sq_nonneg _)
  set N := ∫ p in cylinder Ω T, ‖η p.1 p.2‖ ^ 2 with hN
  have hηsq : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ‖η p.1 p.2‖ ^ 2)
      (volume.restrict (cylinder Ω T)) :=
    (memLp_two_iff_integrable_sq_norm hη.aestronglyMeasurable).1 hη
  have hgradb : ∀ m, ∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2‖ ^ 2 ≤
      2 * (∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) + 2 * N := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hd2 m).const_mul _)
      (hηsq.const_mul _)]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm
      (hφm m).2.aestronglyMeasurable).1 (hφm m).2) (((hd2 m).const_mul _).add
      (hηsq.const_mul _)) fun p => ?_
    have h := norm_add_le (gradient (φ m p.1) p.2 - η p.1 p.2) (η p.1 p.2)
    rw [sub_add_cancel] at h
    have h0 := norm_nonneg (gradient (φ m p.1) p.2)
    have h2 := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (‖gradient (φ m p.1) p.2 - η p.1 p.2‖ - ‖η p.1 p.2‖)]
  -- the sequence of identities
  have hid := fun m => identity_timeAverage hΩ hΩb hk hkb hw hη hW' hθ hθc hθT (hφ m)
  -- lower bound for the right-hand sides
  have hR : ∀ m, -(K * √(Θ * ∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) *
      √(Θ * (2 * (∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) + 2 * N))) ≤
      ∫ x in Ω, k x * inner ℝ (∫ τ in Ioo 0 T, θ τ • η τ x)
        (∫ τ in Ioo 0 T, θ τ • gradient (φ m τ) x) := by
    intro m
    have hGa := timeAverage_memLp hΩb (F := fun p => gradient (φ m p.1) p.2) (hφm m).2
      hθ.continuous hCθa
    set G := fun x => ∫ τ in Ioo 0 T, θ τ • gradient (φ m τ) x with hG
    set H := fun x => ∫ τ in Ioo 0 T, θ τ • η τ x with hHdef
    have hDa := timeAverage_memLp hΩb (F := fun p => η p.1 p.2 - gradient (φ m p.1) p.2)
      (hη.sub (hφm m).2) hθ.continuous hCθa
    have hsub := timeAverage_sub hΩb (F := Function.uncurry η)
      (G := fun p => gradient (φ m p.1) p.2) hη (hφm m).2 hθ.continuous hCθa
    have hD : MemLp (fun x => H x - G x) 2 (volume.restrict Ω) := hH.sub hGa.1
    -- integrability of the three inner-product integrands
    have hint : ∀ {a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
        MemLp a 2 (volume.restrict Ω) → MemLp b 2 (volume.restrict Ω) →
        Integrable (fun x => k x * inner ℝ (a x) (b x)) (volume.restrict Ω) := by
      intro a b ha hb
      refine Integrable.mono' ((ha.norm.integrable_mul hb.norm).const_mul K) ?_ ?_
      · exact (hk.aestronglyMeasurable).mul
          (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
      · filter_upwards [hmemΩ] with x hx
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := abs_real_inner_le_norm (a x) (b x)
        simp only [Pi.mul_apply]
        nlinarith [hkb x hx, abs_nonneg (k x), abs_nonneg (inner ℝ (a x) (b x)),
          mul_nonneg (norm_nonneg (a x)) (norm_nonneg (b x))]
    have e1 : ∫ x in Ω, k x * inner ℝ (H x) (G x) =
        (∫ x in Ω, k x * inner ℝ (G x) (G x)) + ∫ x in Ω, k x * inner ℝ (H x - G x) (G x) := by
      rw [← integral_add (hint hGa.1 hGa.1) (hint hD hGa.1)]
      congr 1
      funext x
      rw [inner_sub_left]
      ring
    have e2 : 0 ≤ ∫ x in Ω, k x * inner ℝ (G x) (G x) := by
      refine setIntegral_nonneg_ae hΩ.measurableSet (Eventually.of_forall fun x hx => ?_)
      exact mul_nonneg (hk0 x hx) real_inner_self_nonneg
    have e3 : -(K * (√(∫ x in Ω, ‖H x - G x‖ ^ 2) * √(∫ x in Ω, ‖G x‖ ^ 2))) ≤
        ∫ x in Ω, k x * inner ℝ (H x - G x) (G x) := by
      have h1 := abs_integral_mul_le hD.norm hGa.1.norm
      have hb1 : Integrable (fun x => K * (‖H x - G x‖ * ‖G x‖)) (volume.restrict Ω) :=
        (hD.norm.integrable_mul hGa.1.norm).const_mul K
      have hle : ∫ x in Ω, |k x * inner ℝ (H x - G x) (G x)| ≤
          ∫ x in Ω, K * (‖H x - G x‖ * ‖G x‖) := by
        refine integral_mono_ae (hint hD hGa.1).abs hb1 ?_
        filter_upwards [hmemΩ] with x hx
        rw [abs_mul]
        exact mul_le_mul (hkb x hx) (abs_real_inner_le_norm _ _) (abs_nonneg _) hK0
      have h3 := abs_integral_le_integral_abs (μ := volume.restrict Ω)
        (f := fun x => k x * inner ℝ (H x - G x) (G x))
      rw [integral_const_mul] at hle
      have h4 := (le_abs_self _).trans h1
      have h5 := mul_le_mul_of_nonneg_left h4 hK0
      have h6 := neg_abs_le (∫ x in Ω, k x * inner ℝ (H x - G x) (G x))
      linarith
    have e4 : ∫ x in Ω, ‖H x - G x‖ ^ 2 ≤
        Θ * ∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2 := by
      have h := hDa.2
      simp only [norm_sub_rev (η _ _)] at h
      refine le_trans (le_of_eq ?_) h
      refine integral_congr_ae ?_
      filter_upwards [hsub] with x hx
      simp only [H, G, Function.uncurry] at hx ⊢
      rw [hx]
    have e5 : ∫ x in Ω, ‖G x‖ ^ 2 ≤
        Θ * (2 * (∫ p in cylinder Ω T, ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) + 2 * N) :=
      hGa.2.trans (mul_le_mul_of_nonneg_left (hgradb m) hΘ0)
    have e6 := Real.sqrt_le_sqrt e4
    have e7 := Real.sqrt_le_sqrt e5
    have e8 := mul_le_mul e6 e7 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have e9 := mul_le_mul_of_nonneg_left e8 hK0
    rw [e1]
    nlinarith
  -- convergence of the left-hand sides
  have hBm : ∀ m, MemLp (fun x => ∫ τ in Ioo 0 T, θ τ * φ m τ x) 2 (volume.restrict Ω) :=
    fun m => (timeAverage_memLp hΩb (F := fun p => φ m p.1 p.2) (hφm m).1 hθ.continuous hCθa).1
  have hLb : ∀ m, |(∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) *
      (∫ τ in Ioo 0 T, θ τ * φ m τ x)) -
      ∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * ∫ τ in Ioo 0 T, θ τ * w τ x| ≤
      √(∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) ^ 2) *
        √(Θ * ∫ p in cylinder Ω T, (φ m p.1 p.2 - w p.1 p.2) ^ 2) := by
    intro m
    rw [← integral_sub (f := fun x => (∫ τ in Ioo 0 T, deriv θ τ * w τ x) *
        (∫ τ in Ioo 0 T, θ τ * φ m τ x))
      (g := fun x => (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * ∫ τ in Ioo 0 T, θ τ * w τ x)
      (hA.integrable_mul (hBm m)) (hA.integrable_mul hB)]
    have h1 := abs_integral_mul_le hA ((hBm m).sub hB)
    simp only [Pi.sub_apply] at h1
    have e : (fun x => (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * (∫ τ in Ioo 0 T, θ τ * φ m τ x) -
        (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * ∫ τ in Ioo 0 T, θ τ * w τ x) =
        fun x => (∫ τ in Ioo 0 T, deriv θ τ * w τ x) *
          ((∫ τ in Ioo 0 T, θ τ * φ m τ x) - ∫ τ in Ioo 0 T, θ τ * w τ x) := by
      funext x; ring
    rw [e]
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    have hDa := timeAverage_memLp hΩb (F := fun p => φ m p.1 p.2 - w p.1 p.2)
      ((hφm m).1.sub hw) hθ.continuous hCθa
    have hsub := timeAverage_sub hΩb (F := fun p => φ m p.1 p.2)
      (G := Function.uncurry w) (hφm m).1 hw hθ.continuous hCθa
    have h2 := hDa.2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    refine le_trans (le_of_eq ?_) h2
    refine integral_congr_ae ?_
    filter_upwards [hsub] with x hx
    simp only [Function.uncurry, smul_eq_mul] at hx ⊢
    rw [hx]
  have hL : Tendsto (fun m => ∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) *
      (∫ τ in Ioo 0 T, θ τ * φ m τ x)) atTop
      (𝓝 (∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) * ∫ τ in Ioo 0 T, θ τ * w τ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => (hLb m)) ?_
    have hcont : Continuous fun d : ℝ =>
        √(∫ x in Ω, (∫ τ in Ioo 0 T, deriv θ τ * w τ x) ^ 2) * √(Θ * d) := by fun_prop
    have h := (hcont.tendsto 0).comp hc1
    simp only [Function.comp_def, mul_zero, Real.sqrt_zero] at h
    exact h
  have hr : Tendsto (fun m => -(K * √(Θ * ∫ p in cylinder Ω T,
      ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) * √(Θ * (2 * (∫ p in cylinder Ω T,
        ‖gradient (φ m p.1) p.2 - η p.1 p.2‖ ^ 2) + 2 * N)))) atTop (𝓝 0) := by
    have hcont : Continuous fun d : ℝ => -(K * √(Θ * d) * √(Θ * (2 * d + 2 * N))) := by
      fun_prop
    have h := (hcont.tendsto 0).comp hc2
    simp only [Function.comp_def, mul_zero, Real.sqrt_zero, zero_mul, neg_zero] at h
    exact h
  exact le_of_tendsto_of_tendsto' hr hL fun m => (hR m).trans_eq (hid m).symm

/-- Shifting a weight supported before `T` to the left keeps it supported before `T`. -/
private theorem shift_weight {T : ℝ} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθT : tsupport θ ⊆ Iio T) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fun τ => θ (τ + s)) ∧ HasCompactSupport (fun τ => θ (τ + s)) ∧
      tsupport (fun τ => θ (τ + s)) ⊆ Iio T := by
  refine ⟨hθ.comp (contDiff_id.add contDiff_const), hθc.comp_homeomorph (Homeomorph.addRight s),
    ?_⟩
  have hsub : tsupport (fun τ => θ (τ + s)) ⊆ (fun τ => τ + s) ⁻¹' tsupport θ := by
    refine closure_minimal (fun τ hτ => subset_tsupport _ hτ) ?_
    exact (isClosed_tsupport θ).preimage (continuous_id.add continuous_const)
  intro τ hτ
  have h := hθT (hsub hτ)
  simp only [mem_Iio] at h ⊢
  linarith

/-- **Vanishing time averages.** For a homogeneous energy-class weak solution and a smooth weight
`θ` supported before `T`, `∫_{(0, T)} θ w(·, x) = 0` for almost every `x ∈ Ω`: the quantity
`s ↦ ∫_Ω (∫ θ(· + s) w)²` is nondecreasing in `s ≥ 0` by the energy inequality and vanishes
for large `s`. -/
private theorem timeAverage_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {T K : ℝ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : Measurable k) (hk0 : ∀ x ∈ Ω, 0 ≤ k x) (hkK : ∀ x ∈ Ω, k x ≤ K) (hK0 : 0 ≤ K)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsDirichletEnergy Ω T w η)
    (hW : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(w p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
        k p.2 * inner ℝ (η p.1 p.2) (gradient (φ p.1) p.2)) = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθT : tsupport θ ⊆ Iio T) :
    ∀ᵐ x ∂(volume.restrict Ω), ∫ τ in Ioo 0 T, θ τ * w τ x = 0 := by
  have := isFiniteMeasure_cylinder hΩb T
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hw := hE.1
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hθ'c : Continuous (deriv θ) := hθ.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨Cθ', hCθ'⟩ := hθ'c.bounded_above_of_compact_support hθc.deriv
  have hCθa : ∀ t, |θ t| ≤ Cθ := fun t => by simpa using hCθ t
  have hCθ'a : ∀ t, |deriv θ t| ≤ Cθ' := fun t => by simpa using hCθ' t
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp) t).hasDerivAt
  set I : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x => ∫ τ in Ioo 0 T, θ (τ + s) * w τ x
    with hI
  set I' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x => ∫ τ in Ioo 0 T, deriv θ (τ + s) * w τ x with hI'
  have hIm : ∀ s, MemLp (I s) 2 (volume.restrict Ω) := fun s =>
    (timeAverage_memLp hΩb (F := Function.uncurry w) hw
      (hθ.continuous.comp (continuous_id.add continuous_const)) (fun t => hCθa (t + s))).1
  have hI'm : ∀ s, MemLp (I' s) 2 (volume.restrict Ω) := fun s =>
    (timeAverage_memLp hΩb (F := Function.uncurry w) hw
      (hθ'c.comp (continuous_id.add continuous_const)) (fun t => hCθ'a (t + s))).1
  -- the dominating function
  set W : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∫ τ in Ioo 0 T, (1 : ℝ) * |w τ x| with hW'
  have hWm : MemLp W 2 (volume.restrict Ω) :=
    (timeAverage_memLp hΩb (F := fun p => |w p.1 p.2|) hw.abs continuous_const
      (C := 1) (fun _ => by simp)).1
  have hwi : Integrable (Function.uncurry w) (volume.restrict (cylinder Ω T)) :=
    hw.integrable one_le_two
  rw [restrict_cylinder] at hwi
  have hbd : ∀ᵐ x ∂(volume.restrict Ω), ∀ s, |I s x| ≤ Cθ * W x ∧ |I' s x| ≤ Cθ' * W x ∧
      HasDerivAt (fun s => I s x) (I' s x) s := by
    filter_upwards [hwi.prod_left_ae] with x hx
    have hxa : Integrable (fun τ => |w τ x|) (volume.restrict (Ioo 0 T)) := hx.abs
    intro s
    refine ⟨?_, ?_, ?_⟩
    · refine (abs_integral_le_integral_abs).trans ?_
      simp only [W, one_mul]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hxa.const_mul _) (Eventually.of_forall fun τ => ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hCθa _) (abs_nonneg _)
    · refine (abs_integral_le_integral_abs).trans ?_
      simp only [W, one_mul]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hxa.const_mul _) (Eventually.of_forall fun τ => ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hCθ'a _) (abs_nonneg _)
    · have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 T))
        (F := fun s τ => θ (τ + s) * w τ x) (F' := fun s τ => deriv θ (τ + s) * w τ x)
        (x₀ := s) (bound := fun τ => Cθ' * |w τ x|) (s := univ) Filter.univ_mem
        (Eventually.of_forall fun s' =>
          ((hθ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable).mul
            hx.aestronglyMeasurable)
        (hx.bdd_mul ((hθ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by simpa using hCθa (t + s)))
        (((hθ'c.comp (continuous_id.add continuous_const)).aestronglyMeasurable).mul
          hx.aestronglyMeasurable)
        (Eventually.of_forall fun τ s' _ => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hCθ'a _) (abs_nonneg _))
        (hxa.const_mul _)
        (Eventually.of_forall fun τ s' _ => by
          have h1 := (hθd (τ + s')).comp s' ((hasDerivAt_id s').const_add τ)
          simp only [mul_one] at h1
          exact h1.mul_const (w τ x))
      exact h.2
  have hWi : Integrable (fun x => 2 * (Cθ * W x) * (Cθ' * W x)) (volume.restrict Ω) := by
    have := hWm.integrable_sq.const_mul (2 * Cθ * Cθ')
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    ring
  set G : ℝ → ℝ := fun s => ∫ x in Ω, I s x ^ 2 with hG
  have hGd : ∀ s, HasDerivAt G (∫ x in Ω, ((2 : ℕ) : ℝ) * I s x ^ (2 - 1) * I' s x) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
      (F := fun s x => I s x ^ 2) (F' := fun s x => ((2 : ℕ) : ℝ) * I s x ^ (2 - 1) * I' s x)
      (x₀ := s) (bound := fun x => 2 * (Cθ * W x) * (Cθ' * W x)) (s := univ) Filter.univ_mem
      (Eventually.of_forall fun s' => (hIm s').aestronglyMeasurable.pow 2)
      (hIm s).integrable_sq
      ((aestronglyMeasurable_const.mul ((hIm s).aestronglyMeasurable.pow _)).mul
        (hI'm s).aestronglyMeasurable) ?_ hWi ?_).2
    · filter_upwards [hbd] with x hx s' _
      obtain ⟨h1, h2, -⟩ := hx s'
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, norm_mul, Real.norm_eq_abs,
        abs_two]
      have h0 : 0 ≤ Cθ * W x := (abs_nonneg _).trans h1
      calc 2 * |I s' x| * |I' s' x| ≤ 2 * (Cθ * W x) * |I' s' x| := by
            gcongr
        _ ≤ 2 * (Cθ * W x) * (Cθ' * W x) := by gcongr
    · filter_upwards [hbd] with x hx s' _
      exact (hx s').2.2.pow 2
  have hGd' : ∀ s, 0 ≤ s → 0 ≤ deriv G s := by
    intro s hs
    rw [(hGd s).deriv]
    obtain ⟨h1, h2, h3⟩ := shift_weight hθ hθc hθT hs
    have hk := key_inequality hΩ hΩb hk hk0 hkK hK0 hE hW h1 h2 h3
    simp only [deriv_comp_add_const] at hk
    have e : (fun x => ((2 : ℕ) : ℝ) * I s x ^ (2 - 1) * I' s x) =
        fun x => 2 * ((∫ τ in Ioo 0 T, deriv θ (τ + s) * w τ x) *
          ∫ τ in Ioo 0 T, θ (τ + s) * w τ x) := by
      funext x
      simp only [I, I', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rw [e, integral_const_mul]
    exact mul_nonneg zero_le_two hk
  have hmono : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hGd s).continuousAt.continuousWithinAt)
      (fun s _ => (hGd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    exact hGd' s (le_of_lt hs)
  -- large shifts
  obtain ⟨R, hR⟩ := hθc.isCompact.isBounded.subset_closedBall 0
  have hlarge : G (max R 0 + 1) = 0 := by
    have : ∀ x, I (max R 0 + 1) x = 0 := by
      intro x
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      have : θ (τ + (max R 0 + 1)) = 0 := by
        by_contra h
        have h2 := hR (subset_tsupport _ h)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
        have := hτ.1
        have := le_abs_self (τ + (max R 0 + 1))
        have := le_max_left R 0
        linarith
      simp [this]
    simp [G, this]
  have hG0 : G 0 = 0 := by
    have h1 := hmono (mem_Ici.2 le_rfl) (show max R 0 + 1 ∈ Ici (0 : ℝ) by
      simp only [mem_Ici]; positivity) (by positivity)
    rw [hlarge] at h1
    exact le_antisymm h1 (integral_nonneg fun x => sq_nonneg _)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (I 0 x))
    (hIm 0).integrable_sq).1 hG0
  filter_upwards [h0] with x hx
  simp only [I, add_zero, Pi.zero_apply] at hx
  exact pow_eq_zero_iff (by norm_num) |>.1 hx

/-- **Moments determine a function.** If `f` is integrable on `(0, T)` and all its moments
`∫_{(0, T)} f τᵐ` vanish, then `f = 0` almost everywhere on `(0, T)`. -/
private theorem ae_eq_zero_of_moments {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T))
    (hm : ∀ m : ℕ, ∫ τ in Ioo 0 T, f τ * τ ^ m = 0) :
    ∀ᵐ τ, τ ∈ Ioo 0 T → f τ = 0 := by
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
      IntegrableOn (fun τ => f τ * g τ) (Ioo 0 T) := by
    intro g hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine Integrable.mul_bdd (c := C) hf
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact hC τ (Ioo_subset_Icc_self hτ)
  have hp : ∀ p : Polynomial ℝ, ∫ τ in Ioo 0 T, f τ * p.eval τ = 0 := by
    intro p
    have e : (fun τ => f τ * p.eval τ) =
        fun τ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (f τ * τ ^ i) := by
      funext τ
      rw [p.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, integral_finsetSum _ (fun i _ =>
      (hcont _ (continuous_pow i).continuousOn).const_mul _)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hm i, mul_zero]
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn
    fun g hg _ hgT => ?_
  have hgcont : Continuous g := hg.continuous
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun τ hτ => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hτ (hgT h)), zero_smul]]
  simp only [smul_eq_mul]
  set A := ∫ τ in Ioo 0 T, |f τ| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hε : ∀ ε > 0, |∫ τ in Ioo 0 T, g τ * f τ| ≤ ε * A := by
    intro ε hε
    obtain ⟨p, hp'⟩ := exists_polynomial_near_of_continuousOn 0 T g hgcont.continuousOn ε hε
    have e : ∫ τ in Ioo 0 T, g τ * f τ = ∫ τ in Ioo 0 T, f τ * (g τ - p.eval τ) := by
      have h1 := integral_sub (hcont g hgcont.continuousOn)
        (hcont (fun τ => p.eval τ) (polynomial_contDiff p).continuous.continuousOn)
      rw [hp p, sub_zero] at h1
      rw [show (∫ τ in Ioo 0 T, g τ * f τ) = ∫ τ in Ioo 0 T, f τ * g τ by
        congr 1; funext τ; ring, ← h1]
      congr 1
      funext τ
      ring
    rw [e, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ (hf.abs.const_mul ε) ?_)
    · exact ((hcont g hgcont.continuousOn).sub
        (hcont (fun τ => p.eval τ) (polynomial_contDiff p).continuous.continuousOn)).abs.congr
        (Eventually.of_forall fun τ => by simp [mul_sub])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [abs_mul, mul_comm ε]
      have := hp' τ (Ioo_subset_Icc_self hτ)
      rw [abs_sub_comm] at this
      exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
  by_contra hne
  have hpos : 0 < |∫ τ in Ioo 0 T, g τ * f τ| := abs_pos.2 hne
  have h := hε (|∫ τ in Ioo 0 T, g τ * f τ| / (2 * (A + 1))) (by positivity)
  have h2 : |∫ τ in Ioo 0 T, g τ * f τ| / (2 * (A + 1)) * A ≤
      |∫ τ in Ioo 0 T, g τ * f τ| / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- A smooth cutoff equal to `1` on `[0, T - T / (j + 2)]` and supported before `T`. -/
private theorem exists_cutoff {T : ℝ} (hT : 0 < T) (j : ℕ) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Iio T ∧
      ∀ τ ∈ Icc 0 (T - T / (j + 2)), ζ τ = 1 := by
  have hδ : 0 < T / (j + 2) := by positivity
  have hδT : T / (j + 2) < T := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  set δ := T / (j + 2)
  let f : ContDiffBump ((T - δ) / 2) :=
    ⟨(T - δ) / 2, (T - δ) / 2 + δ / 2, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun τ hτ => f.one_of_mem_closedBall ?_⟩
  · rw [f.tsupport_eq]
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq] at hτ
    simp only [mem_Iio]
    have := (abs_le.1 hτ).2
    have e : f.rOut = (T - δ) / 2 + δ / 2 := rfl
    linarith
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have e : f.rIn = (T - δ) / 2 := rfl
    constructor <;> linarith [hτ.1, hτ.2]

/-- **Uniqueness core.** A homogeneous energy-class weak solution with `k ≥ 0` vanishes:
`∫_Q w² = 0`. -/
private theorem integral_sq_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {T K : ℝ} (hT : 0 < T) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hk : Measurable k) (hk0 : ∀ x ∈ Ω, 0 ≤ k x)
    (hkK : ∀ x ∈ Ω, k x ≤ K) (hK0 : 0 ≤ K) {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsDirichletEnergy Ω T w η)
    (hW : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(w p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
        k p.2 * inner ℝ (η p.1 p.2) (gradient (φ p.1) p.2)) = 0) :
    ∫ p in cylinder Ω T, w p.1 p.2 ^ 2 = 0 := by
  have := isFiniteMeasure_cylinder hΩb T
  choose ζ hζs hζc hζT hζ1 using exists_cutoff hT
  have hmom : ∀ j m : ℕ, ∀ᵐ x ∂(volume.restrict Ω),
      ∫ τ in Ioo 0 T, ζ j τ * τ ^ m * w τ x = 0 := fun j m =>
    timeAverage_eq_zero hΩ hΩb hk hk0 hkK hK0 hE hW ((hζs j).mul (contDiff_id.pow m))
      (hζc j).mul_right (tsupport_mul_subset_left.trans (hζT j))
  have hmom' : ∀ᵐ x ∂(volume.restrict Ω), ∀ j m : ℕ,
      ∫ τ in Ioo 0 T, ζ j τ * τ ^ m * w τ x = 0 := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; exact hmom j
  have hw := hE.1
  have hwi : Integrable (Function.uncurry w) (volume.restrict (cylinder Ω T)) :=
    hw.integrable one_le_two
  have hw2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 p.2 ^ 2)
      (volume.restrict (cylinder Ω T)) := hw.integrable_sq
  rw [integral_cylinder hw2]
  rw [restrict_cylinder] at hwi
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmom', hwi.prod_left_ae] with x hx hxi
  choose Cζ hCζ using fun j => (hζs j).continuous.bounded_above_of_compact_support (hζc j)
  have hj : ∀ j, ∀ᵐ τ, τ ∈ Ioo 0 T → ζ j τ * w τ x = 0 := by
    intro j
    refine ae_eq_zero_of_moments (f := fun τ => ζ j τ * w τ x)
      (hxi.bdd_mul (hζs j).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t => hCζ j t)) fun m => ?_
    refine (integral_congr_ae (Eventually.of_forall fun τ => ?_)).trans (hx j m)
    ring
  rw [← ae_all_iff] at hj
  have hz : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), w τ x ^ 2 = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hj] with τ hτ hmem
    obtain ⟨j, hj⟩ := exists_nat_ge (T / (T - τ))
    have hTτ : 0 < T - τ := by linarith [hmem.2]
    have h1 : T / ((j : ℝ) + 2) ≤ T - τ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hTτ] at hj
      nlinarith [hmem.1]
    have h2 := hζ1 j τ ⟨hmem.1.le, by linarith⟩
    have h3 := hτ j hmem
    rw [h2, one_mul] at h3
    rw [h3]
    ring
  exact integral_eq_zero_of_ae hz

private theorem integrable_energy_error {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩb : Bornology.IsBounded Ω) {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hy : MemLp (Function.uncurry y) 2 (volume.restrict (cylinder Ω T)))
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Ω T)))
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφc : HasCompactSupport (Function.uncurry φ)) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (φ p.1 p.2 - y p.1 p.2) ^ 2 + ‖gradient (φ p.1) p.2 - g p.1 p.2‖ ^ 2)
      (volume.restrict (cylinder Ω T)) := by
  obtain ⟨m1, m2⟩ := memLp_testFunction (T := T) hΩb hφ hφc
  exact (m1.sub hy).integrable_sq.add
    ((memLp_two_iff_integrable_sq_norm (m2.sub hg).aestronglyMeasurable).1 (m2.sub hg))

private theorem tsupport_sub_subset {X : Type*} [TopologicalSpace X] (f g : X → ℝ) :
    tsupport (fun x => f x - g x) ⊆ tsupport f ∪ tsupport g := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport f).union (isClosed_tsupport g))
  by_contra h
  simp only [mem_union, not_or] at h
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport h.1,
    image_eq_zero_of_notMem_tsupport h.2, sub_zero])

/-- **Energy class of a difference.** -/
private theorem energy_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hΩb : Bornology.IsBounded Ω) {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsDirichletEnergy Ω T y₁ g₁) (h₂ : IsDirichletEnergy Ω T y₂ g₂) :
    IsDirichletEnergy Ω T (fun t x => y₁ t x - y₂ t x) (fun t x => g₁ t x - g₂ t x) := by
  obtain ⟨hy₁, hg₁, φ₁, hφ₁, hl₁⟩ := h₁
  obtain ⟨hy₂, hg₂, φ₂, hφ₂, hl₂⟩ := h₂
  refine ⟨hy₁.sub hy₂, hg₁.sub hg₂, fun m t x => φ₁ m t x - φ₂ m t x, fun m =>
    ⟨(hφ₁ m).1.sub (hφ₂ m).1, (hφ₁ m).2.1.sub (hφ₂ m).2.1,
      (tsupport_sub_subset (Function.uncurry (φ₁ m)) (Function.uncurry (φ₂ m))).trans
        (union_subset (hφ₁ m).2.2 (hφ₂ m).2.2)⟩, ?_⟩
  have hgr : ∀ m t x, gradient (fun x => φ₁ m t x - φ₂ m t x) x =
      gradient (φ₁ m t) x - gradient (φ₂ m t) x := by
    intro m t x
    have h1 : ContDiff ℝ 1 (Function.uncurry (φ₁ m)) := (hφ₁ m).1.of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ 1 (Function.uncurry (φ₂ m)) := (hφ₂ m).1.of_le (by exact_mod_cast le_top)
    simp only [gradient]
    rw [fderiv_fun_sub (hasFDerivAt_space h1 t x).differentiableAt
      (hasFDerivAt_space h2 t x).differentiableAt, map_sub]
  have hi₁ := fun m => integrable_energy_error (T := T) hΩb hy₁ hg₁ (hφ₁ m).1 (hφ₁ m).2.1
  have hi₂ := fun m => integrable_energy_error (T := T) hΩb hy₂ hg₂ (hφ₂ m).1 (hφ₂ m).2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun m => 2 * (∫ p in cylinder Ω T, ((φ₁ m p.1 p.2 - y₁ p.1 p.2) ^ 2 +
      ‖gradient (φ₁ m p.1) p.2 - g₁ p.1 p.2‖ ^ 2)) + 2 * ∫ p in cylinder Ω T,
        ((φ₂ m p.1 p.2 - y₂ p.1 p.2) ^ 2 + ‖gradient (φ₂ m p.1) p.2 - g₂ p.1 p.2‖ ^ 2)) ?_
    (fun m => by dsimp only; exact integral_nonneg fun p => by positivity) (fun m => ?_)
  · simpa using (hl₁.const_mul 2).add (hl₂.const_mul 2)
  · dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi₁ m).const_mul _)
      ((hi₂ m).const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => by positivity)
      (((hi₁ m).const_mul _).add ((hi₂ m).const_mul _)) (Eventually.of_forall fun p => ?_)
    simp only [hgr]
    set a := φ₁ m p.1 p.2 - y₁ p.1 p.2
    set b := φ₂ m p.1 p.2 - y₂ p.1 p.2
    have e1 : φ₁ m p.1 p.2 - φ₂ m p.1 p.2 - (y₁ p.1 p.2 - y₂ p.1 p.2) = a - b := by ring
    have e2 : gradient (φ₁ m p.1) p.2 - gradient (φ₂ m p.1) p.2 - (g₁ p.1 p.2 - g₂ p.1 p.2) =
        (gradient (φ₁ m p.1) p.2 - g₁ p.1 p.2) - (gradient (φ₂ m p.1) p.2 - g₂ p.1 p.2) := by
      abel
    rw [e1, e2]
    set u := gradient (φ₁ m p.1) p.2 - g₁ p.1 p.2
    set v := gradient (φ₂ m p.1) p.2 - g₂ p.1 p.2
    have hn := norm_sub_le u v
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (a + b), sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

/-- **Uniqueness of weak solutions.** Two weak solutions with the same data and a coefficient
continuous on `[0, T]` agree almost everywhere on the cylinder. -/
private theorem isWeakSolution_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {T K : ℝ} (hT : 0 < T) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hk : Measurable k)
    (hk0 : ∀ x ∈ Ω, 0 ≤ k x) (hkK : ∀ x ∈ Ω, k x ≤ K) (hK0 : 0 ≤ K)
    (hc : ContinuousOn c (Icc 0 T)) {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsWeakSolution Ω k c y₀ T y₁ g₁) (h₂ : IsWeakSolution Ω k c y₀ T y₂ g₂) :
    ∀ᵐ p ∂(volume.restrict (cylinder Ω T)), y₁ p.1 p.2 = y₂ p.1 p.2 := by
  have hQ : MeasurableSet (cylinder Ω T) := measurableSet_Ioo.prod hΩ.measurableSet
  have hkb : ∀ x ∈ Ω, |k x| ≤ K := fun x hx => by
    rw [abs_of_nonneg (hk0 x hx)]; exact hkK x hx
  -- a continuous extension of `c` and its primitive
  set c' : ℝ → ℝ := fun t => c (max 0 (min t T)) with hc'
  have hc'c : Continuous c' := hc.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩)
  have hc'eq : ∀ t ∈ Icc 0 T, c' t = c t := fun t ht => by
    simp only [c', min_eq_left ht.2, max_eq_right ht.1]
  set C : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, c' τ with hC
  have hCd : ∀ t, HasDerivAt C (c' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc'c.intervalIntegrable _ _)
      (hc'c.stronglyMeasurableAtFilter _ _) hc'c.continuousAt
  have hβd : ∀ t, HasDerivAt (fun t => exp (-C t)) (-c' t * exp (-C t)) t := fun t => by
    have := ((hCd t).fun_neg).exp
    convert this using 1
    ring
  have hβ0 : exp (-C 0) = 1 := by simp [C]
  have hβ'c : Continuous fun t => -c' t * exp (-C t) :=
    (hc'c.neg).mul (Real.continuous_exp.comp
      (continuous_iff_continuousAt.2 fun t => (hCd t).continuousAt).neg)
  have hcoef : ∀ t ∈ Ioo 0 T, (fun _ => (0 : ℝ)) t * exp (-C t) =
      c t * exp (-C t) + -c' t * exp (-C t) := fun t ht => by
    rw [hc'eq t (Ioo_subset_Icc_self ht)]; ring
  have h₁' := isWeakSolution_mul hΩ hΩb hk hkb hT.le hc h₁ hβd hβ'c hβ0 hcoef
  have h₂' := isWeakSolution_mul hΩ hΩb hk hkb hT.le hc h₂ hβd hβ'c hβ0 hcoef
  -- the difference is a homogeneous solution
  have hE := energy_sub hΩb h₁'.1 h₂'.1
  have hW : ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-((exp (-C p.1) * y₁ p.1 p.2 - exp (-C p.1) * y₂ p.1 p.2) *
        deriv (fun t => φ t p.2) p.1) + k p.2 * inner ℝ (exp (-C p.1) • g₁ p.1 p.2 -
          exp (-C p.1) • g₂ p.1 p.2) (gradient (φ p.1) p.2)) = 0 := by
    intro φ hφ
    have e₁ := h₁'.2 φ hφ
    have e₂ := h₂'.2 φ hφ
    obtain ⟨a1, a2, -, -⟩ := integrable_weak_parts (c := fun _ => 0) hΩ hΩb hk hkb
      continuousOn_const h₁'.1.1 h₁'.1.2.1 hφ.1 hφ.2.1
    obtain ⟨b1, b2, -, -⟩ := integrable_weak_parts (c := fun _ => 0) hΩ hΩb hk hkb
      continuousOn_const h₂'.1.1 h₂'.1.2.1 hφ.1 hφ.2.1
    simp only [zero_mul, sub_zero] at e₁ e₂
    have i₁ := a1.neg.add a2
    have i₂ := b1.neg.add b2
    have hsub := integral_sub i₁ i₂
    simp only [Pi.add_apply, Pi.neg_apply] at hsub
    rw [e₁, e₂, sub_self] at hsub
    rw [← hsub]
    congr 1
    funext p
    rw [inner_sub_left]
    ring
  have h0 := integral_sq_eq_zero hT hΩ hΩb hk hk0 hkK hK0 hE hW
  have := isFiniteMeasure_cylinder hΩb T
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (exp (-C p.1) * y₁ p.1 p.2 - exp (-C p.1) * y₂ p.1 p.2) ^ 2)
      (volume.restrict (cylinder Ω T)) := hE.1.integrable_sq
  have h1 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hint).1 h0
  filter_upwards [h1] with p hp
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, ← mul_sub, mul_eq_zero,
    (exp_pos _).ne', false_or, sub_eq_zero] at hp
  exact hp

/-! ### States of the tumor-control model -/

/-- **Transferring a state to another supply.** A state `(y, g)` of the supply `u₀`, multiplied by
`exp (A t)` with `A' = d(s_u) - d(s_{u₀})` on `(0, T)` and `A 0 = 0`, is a state of `u`. -/
private theorem isState_of_isState {P : Problem n} (hP : P.Hypotheses) {u₀ u : ℝ → ℝ}
    (hc : ContinuousOn (fun t => P.d (drugConcentration P.M₀ u₀ t)) (Icc 0 P.T))
    {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (h : P.IsState u₀ y g)
    {A a : ℝ → ℝ} (hA : ∀ t, HasDerivAt A (a t) t) (ha : Continuous a) (hA0 : A 0 = 0)
    (hau : ∀ t ∈ Ioo 0 P.T,
      a t = P.d (drugConcentration P.M₀ u t) - P.d (drugConcentration P.M₀ u₀ t)) :
    P.IsState u (fun t x => exp (A t) * y t x) (fun t x => exp (A t) • g t x) := by
  obtain ⟨k₀, k₁, hk₀, hkb⟩ := hP.k_bounds
  have hkb' : ∀ x ∈ P.Ω, |P.k x| ≤ k₁ := fun x hx => by
    rw [abs_of_nonneg (hk₀.le.trans (hkb x hx).1)]; exact (hkb x hx).2
  have hβ : ∀ t, HasDerivAt (fun t => exp (A t)) (a t * exp (A t)) t := fun t => by
    have := (hA t).exp
    convert this using 1
    ring
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  exact isWeakSolution_mul hP.isOpen_Ω hP.isBounded_Ω hP.measurable_k hkb' hP.T_pos.le hc h hβ
    (ha.mul (Real.continuous_exp.comp hAc)) (by simp [hA0]) fun t ht => by
      rw [hau t ht]
      ring

private theorem continuous_clamp (T : ℝ) : Continuous fun τ : ℝ => max 0 (min τ T) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (τ : ℝ) : max 0 (min τ T) ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem clamp_eq {T τ : ℝ} (hτ : τ ∈ Icc 0 T) : max 0 (min τ T) = τ := by
  rw [min_eq_left hτ.2, max_eq_right hτ.1]

/-- The concentration as an `L²` pairing on `(0, T)`. -/
private theorem drugConcentration_eq_setIntegral {M₀ T t : ℝ} (u : ℝ → ℝ) (ht : t ∈ Icc 0 T) :
    drugConcentration M₀ u t =
      ∫ τ in Ioo 0 T, u τ * (Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ))) τ := by
  rw [drugConcentration_eq_integral, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]
  have e : ∀ τ, u τ * (Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ))) τ =
      (Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ)) * u τ) τ := by
    intro τ
    by_cases h : τ ∈ Ioo 0 t <;> simp [h, mul_comm]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_self, min_eq_right ht.2]

private theorem memLp_kernel {M₀ T t : ℝ} (hM : 0 ≤ M₀) :
    MemLp ((Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ)))) 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ τ, |(Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ))) τ| ≤ 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hb : ∀ τ, |(Ioo 0 t).indicator (fun τ => exp (-M₀ * (t - τ))) τ| ≤ 1 := by
    intro τ
    by_cases h : τ ∈ Ioo 0 t
    · simp only [h, indicator_of_mem, abs_exp]
      exact exp_le_one_iff.2 (by nlinarith [h.2])
    · simp [h]
  have hc : Continuous fun τ => exp (-M₀ * (t - τ)) := by fun_prop
  exact ⟨MemLp.of_bound (hc.aestronglyMeasurable.indicator measurableSet_Ioo) 1
    (Eventually.of_forall fun τ => by simpa using hb τ), hb⟩

end Helpers

/-- **Penalty approximation of the drug-window-constrained optimal control.** Let the problem `P`
satisfy (i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`) and the window
compatibility condition (6) (`Problem.WindowCompatible`). Let `(Y ε, G ε, U ε)` solve the penalized
Problem (P_ε) for every `ε > 0` (`Problem.IsPenaltyOptimal`). Then there are a sequence
`εₘ > 0` with `εₘ → 0` and a solution `(ŷ, ĝ, û)` of Problem (P) (`Problem.IsOptimal`) such that
`U εₘ → û` weakly in `L²(0, T)` (`∫_{(0, T)} U εₘ v → ∫_{(0, T)} û v` for every `v ∈ L²(0, T)`),
`Y εₘ → ŷ` strongly in `L²(Q) = L²(0, T; L²(Ω))`, and the concentrations `s_{εₘ} → ŝ` strongly in
`L²(0, T)`, where `s_ε = drugConcentration M₀ (U ε)` and `ŝ = drugConcentration M₀ û`.

Condition (6) is assumed: the argument compares `(Y ε, U ε)` with a solution of (P), which
Theorem 1 provides under (6). Without (6) the window can be empty: for `s₋ = 2`, `s₊ = 1` and
`t₀ = T / 2` no profile lies in it (`DrugWindowConcentration.not_inWindow_of_lt`), so (P) has no
admissible triple, while (P_ε) still has solutions.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 3 and its proof, with condition (6) of
Theorem 1, https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem exists_tendsto_isOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    (h6 : P.WindowCompatible) (Y : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (G : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (U : ℝ → ℝ → ℝ)
    (hYGU : ∀ ε, 0 < ε → P.IsPenaltyOptimal ε (Y ε) (G ε) (U ε)) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ y g u, P.IsOptimal y g u ∧
        (∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioo 0 P.T)) →
          Tendsto (fun m => ∫ t in Ioo 0 P.T, U (ε m) t * v t) atTop
            (𝓝 (∫ t in Ioo 0 P.T, u t * v t))) ∧
        Tendsto (fun m => ∫ p in cylinder P.Ω P.T, (Y (ε m) p.1 p.2 - y p.1 p.2) ^ 2) atTop
          (𝓝 0) ∧
        Tendsto (fun m => ∫ t in Ioo 0 P.T,
          (drugConcentration P.M₀ (U (ε m)) t - drugConcentration P.M₀ u t) ^ 2) atTop (𝓝 0)
    := by
  -- standing facts
  have hT : 0 < P.T := hP.T_pos
  have hM : 0 < P.M₀ := hP.M₀_pos
  have hlam : 0 < P.controlCost := hP.controlCost_pos
  have hΩ : IsOpen P.Ω := hP.isOpen_Ω
  have hΩb : Bornology.IsBounded P.Ω := hP.isBounded_Ω
  have hQ : MeasurableSet (cylinder P.Ω P.T) := measurableSet_Ioo.prod hΩ.measurableSet
  have := isFiniteMeasure_cylinder hΩb P.T
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) P.T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hmemQ := ae_restrict_mem (μ := volume) hQ
  obtain ⟨k₀, k₁, hk₀, hkb⟩ := hP.k_bounds
  have hk0 : ∀ x ∈ P.Ω, 0 ≤ P.k x := fun x hx => hk₀.le.trans (hkb x hx).1
  have hkK : ∀ x ∈ P.Ω, P.k x ≤ max k₁ 0 := fun x hx => (hkb x hx).2.trans (le_max_left _ _)
  have hdc : Continuous P.d := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨L, hL⟩ := hP.lipschitzOnWith_d (|t| + 1)
    exact hL.continuousOn.continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  have hIcc : ∀ {u : ℝ → ℝ}, MemLp u 2 (volume.restrict (Ioo 0 P.T)) →
      IntegrableOn u (Icc 0 P.T) := fun hu =>
    IntegrableOn.congr_set_ae (hu.integrable one_le_two) Ioo_ae_eq_Icc.symm
  have hsc : ∀ {u : ℝ → ℝ}, MemLp u 2 (volume.restrict (Ioo 0 P.T)) →
      ContinuousOn (drugConcentration P.M₀ u) (Icc 0 P.T) := fun hu =>
    continuousOn_drugConcentration hT.le (hIcc hu)
  have hcc : ∀ {u : ℝ → ℝ}, MemLp u 2 (volume.restrict (Ioo 0 P.T)) →
      ContinuousOn (fun t => P.d (drugConcentration P.M₀ u t)) (Icc 0 P.T) := fun hu =>
    hdc.comp_continuousOn (hsc hu)
  -- the exponent transferring states between supplies
  set a : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun u₀ u τ =>
    P.d (drugConcentration P.M₀ u (max 0 (min τ P.T))) -
      P.d (drugConcentration P.M₀ u₀ (max 0 (min τ P.T))) with ha_def
  have ha : ∀ {u₀ u : ℝ → ℝ}, MemLp u₀ 2 (volume.restrict (Ioo 0 P.T)) →
      MemLp u 2 (volume.restrict (Ioo 0 P.T)) → Continuous (a u₀ u) := fun hu₀ hu =>
    (hdc.comp ((hsc hu).comp_continuous (continuous_clamp _) (clamp_mem hT.le))).sub
      (hdc.comp ((hsc hu₀).comp_continuous (continuous_clamp _) (clamp_mem hT.le)))
  set A : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun u₀ u t => ∫ τ in (0 : ℝ)..t, a u₀ u τ with hA_def
  have hA : ∀ {u₀ u : ℝ → ℝ}, MemLp u₀ 2 (volume.restrict (Ioo 0 P.T)) →
      MemLp u 2 (volume.restrict (Ioo 0 P.T)) → ∀ t, HasDerivAt (A u₀ u) (a u₀ u t) t :=
    fun hu₀ hu t => intervalIntegral.integral_hasDerivAt_right
      ((ha hu₀ hu).intervalIntegrable _ _) ((ha hu₀ hu).stronglyMeasurableAtFilter _ _)
      (ha hu₀ hu).continuousAt
  have hstate : ∀ {u₀ u : ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
      {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      MemLp u₀ 2 (volume.restrict (Ioo 0 P.T)) → MemLp u 2 (volume.restrict (Ioo 0 P.T)) →
      P.IsState u₀ y g →
      P.IsState u (fun t x => exp (A u₀ u t) * y t x) (fun t x => exp (A u₀ u t) • g t x) :=
    fun hu₀ hu h => isState_of_isState hP (hcc hu₀) h (hA hu₀ hu) (ha hu₀ hu) (by simp [A])
      fun t ht => by simp only [a, clamp_eq (Ioo_subset_Icc_self ht)]
  -- the reference penalized solution and an admissible triple
  have h1 := hYGU 1 one_pos
  have hU1 := h1.1.1
  set uL : ℝ → ℝ := fun _ => loadingRate P.M₀ P.t₀ P.sMinus with huL_def
  have huL : MemLp uL 2 (volume.restrict (Ioo 0 P.T)) := memLp_const _
  have hadm : P.IsAdmissible (fun t x => exp (A (U 1) uL t) * Y 1 t x)
      (fun t x => exp (A (U 1) uL t) • G 1 t x) uL :=
    ⟨huL, hstate hU1 huL h1.1.2, inWindow_loadingRate hM hP.t₀_pos hP.sMinus_pos.le h6⟩
  set J := P.cost (fun t x => exp (A (U 1) uL t) * Y 1 t x) uL with hJ
  have hcostJ : ∀ ε, 0 < ε → P.cost (Y ε) (U ε) ≤ J ∧
      windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ (U ε)) ≤ ε * J :=
    fun ε hε => (hYGU ε hε).cost_le hlam.le hε hadm
  have hUJ : ∀ ε, 0 < ε → ∫ t in Ioo 0 P.T, U ε t ^ 2 ≤ 2 / P.controlCost * J :=
    fun ε hε => (hYGU ε hε).integral_sq_le hlam hε hadm
  -- weak compactness of the penalized controls
  set ε₀ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hε₀_def
  have hε₀ : ∀ m, 0 < ε₀ m := fun m => by positivity
  obtain ⟨φ, hφ, û, hû, hweak⟩ := exists_weak_limit (fun m => U (ε₀ m))
    (fun m => (hYGU _ (hε₀ m)).1.1) (fun m => hUJ _ (hε₀ m))
  set ε : ℕ → ℝ := fun m => ε₀ (φ m) with hε_def
  have hε : ∀ m, 0 < ε m := fun m => hε₀ _
  have hεt : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hUm : ∀ m, MemLp (U (ε m)) 2 (volume.restrict (Ioo 0 P.T)) :=
    fun m => (hYGU _ (hε m)).1.1
  -- pointwise convergence and bounds of the concentrations
  have hsconv : ∀ t ∈ Icc 0 P.T, Tendsto (fun m => drugConcentration P.M₀ (U (ε m)) t) atTop
      (𝓝 (drugConcentration P.M₀ û t)) := by
    intro t ht
    simp only [drugConcentration_eq_setIntegral _ ht]
    exact hweak _ (memLp_kernel hM.le).1
  have hkernel : ∀ t, ∫ τ in Ioo 0 P.T,
      ((Ioo 0 t).indicator (fun τ => exp (-P.M₀ * (t - τ))) τ) ^ 2 ≤ P.T := by
    intro t
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) (Eventually.of_forall fun τ => ?_)).trans (le_of_eq ?_)
    · have h := (memLp_kernel (T := P.T) (t := t) hM.le).2 τ
      rw [← sq_abs]
      nlinarith [abs_nonneg ((Ioo 0 t).indicator (fun τ => exp (-P.M₀ * (t - τ))) τ)]
    · simp [hT.le]
  set S := √(2 / P.controlCost * J) * √P.T with hS
  have hS0 : 0 ≤ S := by positivity
  have hsb : ∀ m, ∀ t ∈ Icc 0 P.T, |drugConcentration P.M₀ (U (ε m)) t| ≤ S := by
    intro m t ht
    rw [drugConcentration_eq_setIntegral _ ht]
    refine (abs_integral_mul_le (hUm m) (memLp_kernel hM.le).1).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (hUJ _ (hε m))) (Real.sqrt_le_sqrt (hkernel t))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hŝb : ∀ t ∈ Icc 0 P.T, |drugConcentration P.M₀ û t| ≤ S := fun t ht =>
    le_of_tendsto ((continuous_abs.tendsto _).comp (hsconv t ht))
      (Eventually.of_forall fun m => hsb m t ht)
  have hmemI := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := P.T))
  -- strong convergence of the concentrations
  have hs2 : Tendsto (fun m => ∫ t in Ioo 0 P.T,
      (drugConcentration P.M₀ (U (ε m)) t - drugConcentration P.M₀ û t) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo 0 P.T))
      (F := fun m t => (drugConcentration P.M₀ (U (ε m)) t - drugConcentration P.M₀ û t) ^ 2)
      (f := fun _ => 0) (fun _ => (2 * S) ^ 2)
      (fun m => ((((hsc (hUm m)).sub (hsc hû)).pow 2).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      (integrable_const _) (fun m => by
        filter_upwards [hmemI] with t ht
        have h1 := hsb m t (Ioo_subset_Icc_self ht)
        have h2 := hŝb t (Ioo_subset_Icc_self ht)
        rw [Real.norm_eq_abs, abs_pow]
        have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
        exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by linarith)) 2)
      (by
        filter_upwards [hmemI] with t ht
        simpa using ((hsconv t (Ioo_subset_Icc_self ht)).sub_const
          (drugConcentration P.M₀ û t)).pow 2)
    simpa using h
  -- the limit lies in the therapeutic window
  have hpen : Tendsto (fun m => windowPenalty P.sPlus P.sMinus P.t₀ P.T
      (drugConcentration P.M₀ (U (ε m)))) atTop
      (𝓝 (windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ û))) := by
    have hcb : ∀ x, |x| ≤ S → |ceilingPenalty P.sPlus x| ≤ (S + |P.sPlus|) ^ 2 := by
      intro x hx
      rw [abs_of_nonneg (ceilingPenalty_nonneg _ _), ceilingPenalty]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
      linarith [le_abs_self x, neg_abs_le P.sPlus]
    have hfb : ∀ x, |x| ≤ S → |floorPenalty P.sMinus x| ≤ (S + |P.sMinus|) ^ 2 := by
      intro x hx
      rw [abs_of_nonneg (floorPenalty_nonneg _ _), floorPenalty]
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
      linarith [neg_abs_le x, le_abs_self P.sMinus]
    have hsub : Ioo P.t₀ P.T ⊆ Icc 0 P.T := fun t ht => ⟨hP.t₀_pos.le.trans ht.1.le, ht.2.le⟩
    have : IsFiniteMeasure (volume.restrict (Ioo P.t₀ P.T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine Tendsto.add ?_ ?_
    · refine tendsto_integral_of_dominated_convergence (fun _ => (S + |P.sPlus|) ^ 2)
        (fun m => (((continuous_ceilingPenalty _).comp_continuousOn (hsc (hUm m))).mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (integrable_const _) (fun m => ?_) ?_
      · filter_upwards [hmemI] with t ht
        exact hcb _ (hsb m t (Ioo_subset_Icc_self ht))
      · filter_upwards [hmemI] with t ht
        exact ((continuous_ceilingPenalty _).tendsto _).comp (hsconv t (Ioo_subset_Icc_self ht))
    · have hmem2 := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := P.t₀) (b := P.T))
      refine tendsto_integral_of_dominated_convergence (fun _ => (S + |P.sMinus|) ^ 2)
        (fun m => (((continuous_floorPenalty _).comp_continuousOn (hsc (hUm m))).mono
          hsub).aestronglyMeasurable measurableSet_Ioo)
        (integrable_const _) (fun m => ?_) ?_
      · filter_upwards [hmem2] with t ht
        exact hfb _ (hsb m t (hsub ht))
      · filter_upwards [hmem2] with t ht
        exact ((continuous_floorPenalty _).tendsto _).comp (hsconv t (hsub ht))
  have hpen0 : Tendsto (fun m => windowPenalty P.sPlus P.sMinus P.t₀ P.T
      (drugConcentration P.M₀ (U (ε m)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => windowPenalty_nonneg _ _ _ _ _) (fun m => (hcostJ _ (hε m)).2) ?_
    simpa using hεt.mul_const J
  have hwin : InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ û) :=
    (windowPenalty_eq_zero_iff hP.t₀_pos.le (hsc hû)).1 (tendsto_nhds_unique hpen hpen0)
  -- the limit state and the identification of the penalized states
  have hŷ := hstate hU1 hû h1.1.2
  have hYeq : ∀ m, ∀ᵐ p ∂(volume.restrict (cylinder P.Ω P.T)),
      Y (ε m) p.1 p.2 = exp (A (U 1) (U (ε m)) p.1) * Y 1 p.1 p.2 := fun m =>
    isWeakSolution_ae_eq hT hΩ hΩb hP.measurable_k hk0 hkK (le_max_right _ _) (hcc (hUm m))
      (hYGU _ (hε m)).1.2 (hstate hU1 (hUm m) h1.1.2)
  -- convergence of the exponents
  obtain ⟨S₁', hS₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsc hU1)
  set S₁ := max S S₁' with hS₁
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdc.continuousOn (s := Icc (-S₁) S₁))
  have hdb : ∀ x, |x| ≤ S₁ → |P.d x| ≤ D := fun x hx => by
    simpa using hD x (abs_le.1 hx)
  have hab : ∀ {u : ℝ → ℝ}, (∀ t ∈ Icc 0 P.T, |drugConcentration P.M₀ u t| ≤ S) →
      ∀ τ, |a (U 1) u τ| ≤ 2 * D := by
    intro u hu τ
    have hc := clamp_mem hT.le τ
    have h1 := hdb _ ((hu _ hc).trans (le_max_left _ _))
    have h2 := hdb _ ((by simpa using hS₁' _ hc : |drugConcentration P.M₀ (U 1) _| ≤ S₁').trans
      (le_max_right _ _))
    exact (abs_sub _ _).trans (by linarith)
  have hAb : ∀ {u : ℝ → ℝ}, (∀ t ∈ Icc 0 P.T, |drugConcentration P.M₀ u t| ≤ S) →
      ∀ t ∈ Icc 0 P.T, |A (U 1) u t| ≤ 2 * D * P.T := by
    intro u hu t ht
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := a (U 1) u) (C := 2 * D) (fun τ _ => hab hu τ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
    have hD0 : 0 ≤ 2 * D := (abs_nonneg _).trans (hab hu 0)
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hD0)
  have hAconv : ∀ t ∈ Icc 0 P.T, Tendsto (fun m => A (U 1) (U (ε m)) t) atTop
      (𝓝 (A (U 1) û t)) := by
    intro t ht
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    simp only [A, intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * D)
      (fun m => (ha hU1 (hUm m)).aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall fun τ => hab (hsb m) τ) (Eventually.of_forall fun τ => ?_)
    exact (((hdc.tendsto _).comp (hsconv _ (clamp_mem hT.le τ))).sub_const _)
  have hAc : ∀ {u : ℝ → ℝ}, MemLp u 2 (volume.restrict (Ioo 0 P.T)) →
      Continuous (A (U 1) u) := fun hu =>
    continuous_iff_continuousAt.2 fun t => (hA hU1 hu t).continuousAt
  set B := exp (2 * D * P.T) with hB
  have hexpb : ∀ {u : ℝ → ℝ}, (∀ t ∈ Icc 0 P.T, |drugConcentration P.M₀ u t| ≤ S) →
      ∀ t ∈ Icc 0 P.T, exp (A (U 1) u t) ≤ B := fun hu t ht =>
    exp_le_exp.2 ((le_abs_self _).trans (hAb hu t ht))
  have hY1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Y 1 p.1 p.2 ^ 2)
      (volume.restrict (cylinder P.Ω P.T)) := h1.1.2.1.1.integrable_sq
  have hY1m := hY1.aestronglyMeasurable
  -- strong convergence of the states
  have hYconv : Tendsto (fun m => ∫ p in cylinder P.Ω P.T,
      (Y (ε m) p.1 p.2 - exp (A (U 1) û p.1) * Y 1 p.1 p.2) ^ 2) atTop (𝓝 0) := by
    have e : ∀ m, ∫ p in cylinder P.Ω P.T,
        (Y (ε m) p.1 p.2 - exp (A (U 1) û p.1) * Y 1 p.1 p.2) ^ 2 =
        ∫ p in cylinder P.Ω P.T, (exp (A (U 1) (U (ε m)) p.1) - exp (A (U 1) û p.1)) ^ 2 *
          Y 1 p.1 p.2 ^ 2 := fun m => integral_congr_ae (by
      filter_upwards [hYeq m] with p hp
      rw [hp]
      ring)
    simp_rw [e]
    have h := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (cylinder P.Ω P.T)) (f := fun _ => 0)
      (F := fun m p => (exp (A (U 1) (U (ε m)) p.1) - exp (A (U 1) û p.1)) ^ 2 *
        Y 1 p.1 p.2 ^ 2)
      (fun p => (2 * B) ^ 2 * Y 1 p.1 p.2 ^ 2)
      (fun m => ((((Real.continuous_exp.comp ((hAc (hUm m)).comp continuous_fst)).sub
        (Real.continuous_exp.comp ((hAc hû).comp continuous_fst))).pow 2).aestronglyMeasurable).mul
        hY1m)
      (hY1.const_mul _) (fun m => by
        filter_upwards [hmemQ] with p hp
        have ht : p.1 ∈ Icc 0 P.T := Ioo_subset_Icc_self hp.1
        have h1 := hexpb (hsb m) p.1 ht
        have h2 := hexpb hŝb p.1 ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs (Y 1 p.1 p.2)]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ 2) (sq_nonneg _)
        have := exp_pos (A (U 1) (U (ε m)) p.1)
        have := exp_pos (A (U 1) û p.1)
        rw [abs_le]
        constructor <;> linarith)
      (by
        filter_upwards [hmemQ] with p hp
        have h := ((Real.continuous_exp.tendsto _).comp
          (hAconv p.1 (Ioo_subset_Icc_self hp.1))).sub_const (exp (A (U 1) û p.1))
        simpa using (h.pow 2).mul_const (Y 1 p.1 p.2 ^ 2))
    simpa using h
  have hYsq : Tendsto (fun m => ∫ p in cylinder P.Ω P.T, Y (ε m) p.1 p.2 ^ 2) atTop
      (𝓝 (∫ p in cylinder P.Ω P.T, (exp (A (U 1) û p.1) * Y 1 p.1 p.2) ^ 2)) := by
    have e : ∀ m, ∫ p in cylinder P.Ω P.T, Y (ε m) p.1 p.2 ^ 2 =
        ∫ p in cylinder P.Ω P.T, exp (A (U 1) (U (ε m)) p.1) ^ 2 * Y 1 p.1 p.2 ^ 2 :=
      fun m => integral_congr_ae (by
        filter_upwards [hYeq m] with p hp
        rw [hp]
        ring)
    simp_rw [e]
    have e2 : ∫ p in cylinder P.Ω P.T, (exp (A (U 1) û p.1) * Y 1 p.1 p.2) ^ 2 =
        ∫ p in cylinder P.Ω P.T, exp (A (U 1) û p.1) ^ 2 * Y 1 p.1 p.2 ^ 2 := by
      congr 1; funext p; ring
    rw [e2]
    refine tendsto_integral_of_dominated_convergence (fun p => B ^ 2 * Y 1 p.1 p.2 ^ 2)
      (fun m => (((Real.continuous_exp.comp ((hAc (hUm m)).comp continuous_fst)).pow
        2).aestronglyMeasurable).mul hY1m)
      (hY1.const_mul _) (fun m => ?_) ?_
    · filter_upwards [hmemQ] with p hp
      have h1 := hexpb (hsb m) p.1 (Ioo_subset_Icc_self hp.1)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs (Y 1 p.1 p.2),
        abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h1 2) (sq_nonneg _)
    · filter_upwards [hmemQ] with p hp
      exact ((((Real.continuous_exp.tendsto _).comp
        (hAconv p.1 (Ioo_subset_Icc_self hp.1))).pow 2).mul_const _)
  -- optimality of the limit
  have hopt : ∀ y' g' u', P.IsAdmissible y' g' u' →
      P.cost (fun t x => exp (A (U 1) û t) * Y 1 t x) û ≤ P.cost y' u' := by
    intro y' g' u' h'
    have hle : ∀ m, P.controlCost / 2 * (2 * (∫ t in Ioo 0 P.T, U (ε m) t * û t) -
        ∫ t in Ioo 0 P.T, û t ^ 2) + 1 / 2 * ∫ p in cylinder P.Ω P.T, Y (ε m) p.1 p.2 ^ 2 ≤
        P.cost y' u' := by
      intro m
      have hc := ((hYGU _ (hε m)).cost_le hlam.le (hε m) h').1
      have hi : 2 * (∫ t in Ioo 0 P.T, U (ε m) t * û t) - ∫ t in Ioo 0 P.T, û t ^ 2 ≤
          ∫ t in Ioo 0 P.T, U (ε m) t ^ 2 := by
        rw [← integral_const_mul, ← integral_sub (f := fun t => 2 * (U (ε m) t * û t))
          (((hUm m).integrable_mul hû).const_mul 2) hû.integrable_sq]
        refine integral_mono ((((hUm m).integrable_mul hû).const_mul 2).sub hû.integrable_sq)
          (hUm m).integrable_sq fun t => ?_
        nlinarith [sq_nonneg (U (ε m) t - û t)]
      have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ P.controlCost / 2)
      have hc2 : 1 / 2 * (∫ p in cylinder P.Ω P.T, Y (ε m) p.1 p.2 ^ 2) +
          P.controlCost / 2 * ∫ t in Ioo 0 P.T, U (ε m) t ^ 2 ≤ P.cost y' u' := hc
      linarith
    have hlim := (((hweak û hû).const_mul 2).sub_const (∫ t in Ioo 0 P.T, û t ^ 2)).const_mul
      (P.controlCost / 2) |>.add (hYsq.const_mul (1 / 2))
    have e : ∫ t in Ioo 0 P.T, û t * û t = ∫ t in Ioo 0 P.T, û t ^ 2 := by
      congr 1; funext t; ring
    have hval : P.controlCost / 2 * (2 * (∫ t in Ioo 0 P.T, û t ^ 2) -
        ∫ t in Ioo 0 P.T, û t ^ 2) + 1 / 2 * ∫ p in cylinder P.Ω P.T,
          (exp (A (U 1) û p.1) * Y 1 p.1 p.2) ^ 2 =
        P.cost (fun t x => exp (A (U 1) û t) * Y 1 t x) û := by
      unfold Problem.cost
      ring
    rw [e, hval] at hlim
    exact le_of_tendsto' hlim hle
  exact ⟨ε, hε, hεt, _, _, û, ⟨⟨hû, hŷ, hwin⟩, hopt⟩, hweak, hYconv, hs2⟩

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted
