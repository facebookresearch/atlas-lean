/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Tests for the colon cancer Fokker–Planck control model.

* `killRate`: with `d = 2`, `s = 1`, `l = 1` it is `1` at `T = L = 1`, not the maximal rate `2`,
  and `0` at `T = 0` (`L / 0 = 0`).
* `drift`: with `a = b = α₁ = 1` and the other rates `0`, the tumour component at
  `T = 1/2` is `1/4` without therapy and `1/8` under the chemotherapy dose `u₁ = 1/4`; with only
  the lymphocyte influx `α = 1` the drift is the unit vector `(0, 0, 0, 1)`; with every coefficient
  `1`, at `(T, N, L, C) = (1, 2, 3, 4)` and doses `(1, 2)`, it is `(-15/4, 2, 21/2, -7)`.
* `controlBox` and `admissibleControls`: the constant dose `(1/2, 1/2)` is admissible for the
  bounds `(1, 1)` on `[0, 1]`, the constant dose `(2, 0)` is not.
* `driftSup`: `0` for the model with every rate `0`, and `1` for the influx-only model on the unit
  ball of `ℝ⁴`.
* `IsBoundedLipschitzDomain`: the interval `(-1, 1) ⊆ ℝ¹` is one, `ℝ¹` (unbounded) is not.
* `IsNoFluxWeakSolution` and `IsStateSolution`: the zero density is a weak solution for every
  drift; a constant density is a weak solution for the zero drift on a bounded set, hence a state
  of the model with every rate `0`; for the influx-only model with dispersions `(1, 1, 1, √2)`,
  the stationary density `exp(C)` is a state on the unit ball of `ℝ⁴`, its diffusive flux
  `σ₄² ∂_C f / 2` cancelling its drift flux `F₄ f = f`; the constant `1` with initial density `0`
  is not a weak solution on the unit ball (`integral_eq_integral_initial`).
* `cost`: `1/2` for `f = f*`, weights `α = ν₁ = ν₂ = 1` and the control `(1, 0)` on `[0, 1]`;
  `π² / 2` for `f - f* = 1` on `(0, 1) × B(0, 1)`, `α = 2` and `ν₁ = ν₂ = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (cylinder IsWeakDerivOn MemCSobolev isWeakDerivOn_zero memCSobolev_zero memSobolevOn_zero_order
    sobolevNorm_zero)
open Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ColonCancerFokkerPlanck

/-- The model with every rate `0`, half-saturation `k = 1`, saturation `s = 1` and exponent
`l = 1`. -/
def zeroParams : Params :=
  { a := 0, b := 0, c := 0, d := 0, s := 1, l := 1, e := 0, f := 0, p := 0, m := 0, j := 0,
    k := 1, q := 0, r₁ := 0, r₂ := 0, α := 0, β := 0, α₁ := 0, α₂ := 0, α₃ := 0, α₄ := 0,
    β₂ := 0, β₃ := 0 }

/-- The model of `zeroParams` with CD8⁺ killing rate `d = 2`. -/
def killParams : Params := { zeroParams with d := 2 }

/-- The model of `zeroParams` with logistic tumour growth `a = b = 1` and chemotherapy kill rate
`α₁ = 1`. -/
def growthParams : Params := { zeroParams with a := 1, b := 1, α₁ := 1 }

/-- The model of `zeroParams` with lymphocyte influx `α = 1`. -/
def influxParams : Params := { zeroParams with α := 1 }

/-- The model with every coefficient `1`. -/
def onesParams : Params :=
  { a := 1, b := 1, c := 1, d := 1, s := 1, l := 1, e := 1, f := 1, p := 1, m := 1, j := 1,
    k := 1, q := 1, r₁ := 1, r₂ := 1, α := 1, β := 1, α₁ := 1, α₂ := 1, α₃ := 1, α₄ := 1,
    β₂ := 1, β₃ := 1 }

/-- The density `exp(C)` of the fourth coordinate. -/
noncomputable def expC (x : E 4) : ℝ := Real.exp (x 3)

/-! ### The killing rate -/

theorem killRate_one :
    killRate killParams (WithLp.toLp 2 ![1, 0, 1, 0]) = 1 := by
  norm_num [killRate, killParams, zeroParams]

theorem killRate_one_ne_max :
    killRate killParams (WithLp.toLp 2 ![1, 0, 1, 0]) ≠ 2 := by
  rw [killRate_one]; norm_num

theorem killRate_tumourFree :
    killRate killParams (WithLp.toLp 2 ![0, 0, 1, 0]) = 0 := by
  norm_num [killRate, killParams, zeroParams]

/-! ### The drift -/

theorem drift_growth_untreated :
    drift growthParams (WithLp.toLp 2 ![1 / 2, 0, 0, 0]) 0 0 = 1 / 4 := by
  norm_num [drift, killRate, growthParams, zeroParams]

theorem drift_growth_treated :
    drift growthParams (WithLp.toLp 2 ![1 / 2, 0, 0, 0]) ![1 / 4, 0] 0 = 1 / 8 := by
  norm_num [drift, killRate, growthParams, zeroParams]

theorem drift_growth_treated_ne :
    drift growthParams (WithLp.toLp 2 ![1 / 2, 0, 0, 0]) ![1 / 4, 0] 0 ≠ 1 / 4 := by
  rw [drift_growth_treated]; norm_num

theorem drift_ones :
    drift onesParams (WithLp.toLp 2 ![1, 2, 3, 4]) ![1, 2] =
      WithLp.toLp 2 ![-15 / 4, 2, 21 / 2, -7] := by
  ext i
  fin_cases i <;> norm_num [drift, killRate, onesParams]

theorem drift_zeroParams (x : E 4) (v : Fin 2 → ℝ) : drift zeroParams x v = 0 := by
  ext i
  fin_cases i <;> simp [drift, killRate, zeroParams]

theorem drift_influxParams (x : E 4) (v : Fin 2 → ℝ) :
    drift influxParams x v = WithLp.toLp 2 ![0, 0, 0, 1] := by
  ext i
  fin_cases i <;> simp [drift, killRate, influxParams, zeroParams]

theorem norm_unit_three : ‖(WithLp.toLp 2 ![0, 0, 0, 1] : E 4)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_four]
  simp

/-! ### Admissible therapies -/

theorem mem_controlBox : ![1 / 2, 1 / 2] ∈ controlBox ![1, 1] := by
  intro i
  fin_cases i <;> norm_num

theorem not_mem_controlBox : ![2, 0] ∉ controlBox ![1, 1] := fun h => by
  have := (h 0).2
  norm_num at this

theorem const_mem_admissibleControls :
    (fun _ => ![1 / 2, 1 / 2]) ∈ admissibleControls 1 ![1, 1] :=
  ⟨fun _ => memLp_const _, fun _ _ => mem_controlBox⟩

theorem const_not_mem_admissibleControls :
    (fun _ => ![2, 0]) ∉ admissibleControls 1 ![1, 1] := fun h =>
  not_mem_controlBox (h.2 0 ⟨le_rfl, zero_le_one⟩)

/-! ### The supremum of the drift -/

theorem driftSup_zeroParams (Ω : Set (E 4)) (D : Fin 2 → ℝ) : driftSup zeroParams Ω D = 0 := by
  apply le_antisymm
  · apply Real.sSup_nonpos
    rintro _ ⟨z, -, rfl⟩
    simp [drift_zeroParams]
  · apply Real.sSup_nonneg
    rintro _ ⟨z, -, rfl⟩
    exact norm_nonneg _

theorem driftSup_influxParams :
    driftSup influxParams (Metric.ball 0 1) ![1, 1] = 1 := by
  have hne : (Metric.ball (0 : E 4) 1 ×ˢ controlBox ![1, 1]).Nonempty :=
    ⟨(0, ![1 / 2, 1 / 2]), Metric.mem_ball_self one_pos, mem_controlBox⟩
  have himg : (fun z : E 4 × (Fin 2 → ℝ) => ‖drift influxParams z.1 z.2‖) =
      fun _ => (1 : ℝ) := by
    funext z
    rw [drift_influxParams, norm_unit_three]
  rw [driftSup, himg, hne.image_const, csSup_singleton]

theorem driftSup_influxParams_ne_zero :
    driftSup influxParams (Metric.ball 0 1) ![1, 1] ≠ 0 := by
  rw [driftSup_influxParams]; norm_num

/-! ### Bounded Lipschitz domains -/

private theorem norm_eq_abs_one (y : E 1) : ‖y‖ = |y 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem isBoundedLipschitzDomain_interval :
    IsBoundedLipschitzDomain (Metric.ball (0 : E 1) 1) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x₀ hx₀ => ?_⟩
  rw [frontier_ball (0 : E 1) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  refine ⟨1, one_pos, -x₀, by rw [norm_neg, hx₀], 0, fun _ => -1, LipschitzWith.const _,
    fun _ _ => rfl, ?_⟩
  have hx0 : |x₀ 0| = 1 := by rw [← norm_eq_abs_one]; exact hx₀
  have hd : ∀ y : E 1, dist y x₀ = |y 0 - x₀ 0| := fun y => by
    rw [dist_eq_norm, norm_eq_abs_one]; rfl
  have hi : ∀ y : E 1, ⟪y, -x₀⟫ = -(y 0 * x₀ 0) := fun y => by
    simp [PiLp.inner_apply, mul_comm]
  ext y
  simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, hd, hi,
    norm_eq_abs_one]
  rcases (abs_eq zero_le_one).mp hx0 with h | h <;> rw [h] <;> constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith [(abs_lt.mp h1).2]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp h2).1], by linarith⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith [(abs_lt.mp h1).1]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp h2).2]⟩, h2⟩

theorem not_isBoundedLipschitzDomain_univ : ¬ IsBoundedLipschitzDomain (univ : Set (E 1)) :=
  fun h => NormedSpace.unbounded_univ ℝ (E 1) h.2.1

/-! ### Weak solutions -/

theorem isNoFluxWeakSolution_zero {n : ℕ} (Ω : Set (E n)) (Tf : ℝ) (σ : Fin n → ℝ)
    (V : ℝ → E n → E n) : IsNoFluxWeakSolution Ω Tf σ V 0 0 := by
  refine ⟨MemLp.zero, memCSobolev_zero 0 Tf Ω, MemLp.zero, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ _ => isWeakDerivOn_zero Ω _, fun ψ _ t _ => ?_⟩
  simp

private theorem mixedDeriv_single (j : Fin 4) (ψ : E 4 → ℝ) :
    mixedDeriv (Pi.single j 1) ψ = partialDeriv j ψ := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private theorem setIntegral_partialDeriv_eq_zero {Ω : Set (E 4)} {ψ : E 4 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) (j : Fin 4) : ∫ x in Ω, partialDeriv j ψ x = 0 := by
  have hdiff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hcont : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    hcont.integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hout : ∀ x, x ∉ Ω → partialDeriv j ψ x = 0 := fun x hx => by
    have hx' : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
    have h0 : fderiv ℝ ψ x = 0 := by
      by_contra h
      exact hx' (support_fderiv_subset ℝ (Function.mem_support.mpr h))
    simp [partialDeriv, h0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E 4 => (1 : ℝ)) (g := ψ) (v := EuclideanSpace.single j 1)
    (by simp)
    (by simpa using hint)
    (by simpa using hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa [partialDeriv] using key

theorem isNoFluxWeakSolution_const {Ω : Set (E 4)} (hΩb : Bornology.IsBounded Ω) (Tf : ℝ)
    (σ : Fin 4 → ℝ) (c : ℝ) : IsNoFluxWeakSolution Ω Tf σ 0 (fun _ => c) (fun _ _ => c) := by
  have hΩf : volume Ω < ⊤ := hΩb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩf.ne
  have hQ : volume (cylinder Tf Ω) < ⊤ := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top hΩf
  have : IsFiniteMeasure (volume.restrict (cylinder Tf Ω)) := isFiniteMeasure_restrict.2 hQ.ne
  refine ⟨memLp_const c, ⟨fun _ _ => memSobolevOn_zero_order (memLp_const c)
    (locallyIntegrableOn_const c), fun t _ => ?_⟩, memLp_const c, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ j => ⟨locallyIntegrableOn_const c, locallyIntegrableOn_zero,
      fun ψ hψ => ?_⟩, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · simp [mixedDeriv_single, integral_const_mul, setIntegral_partialDeriv_eq_zero hψ j]
  · simp

private theorem setIntegral_mul_partialDeriv {Ω : Set (E 4)} {g ψ : E 4 → ℝ}
    (hg : ContDiff ℝ 1 g) (hψ : IsTestFunctionOn Ω ψ) (j : Fin 4) :
    ∫ x in Ω, g x * partialDeriv j ψ x = -∫ x in Ω, partialDeriv j g x * ψ x := by
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hψc : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
    hψ.2.1.fderiv_apply (𝕜 := ℝ) _
  have hout : ∀ x, x ∉ Ω → x ∉ tsupport ψ := fun x hx h => hx (hψ.2.2 h)
  have hz : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hout x hx (subset_tsupport _ h)
  have hfd : ∀ x, x ∉ Ω → fderiv ℝ ψ x = 0 := fun x hx => by
    by_contra h
    exact hout x hx (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [partialDeriv, hfd x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hgc.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hg.continuous.mul hψc).integrable_of_hasCompactSupport hcs.mul_left)
    ((hg.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hgd x) (fun x _ => hψd x)

private theorem isWeakDerivOn_of_contDiff (Ω : Set (E 4)) {g : E 4 → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin 4) : IsWeakDerivOn Ω (Pi.single j 1) g (partialDeriv j g) := by
  have hsum : (∑ i, (Pi.single j 1 : Fin 4 → ℕ) i) = 1 := by
    fin_cases j <;> simp
  have hgc : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgc.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  rw [mixedDeriv_single, setIntegral_mul_partialDeriv hg hψ j, hsum, pow_one, neg_one_mul]

theorem contDiff_expC : ContDiff ℝ 1 expC :=
  Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

theorem partialDeriv_expC (j : Fin 4) (x : E 4) :
    partialDeriv j expC x = Real.exp (x 3) * (EuclideanSpace.single j (1 : ℝ) : E 4) 3 := by
  have h : HasFDerivAt expC (Real.exp (x 3) • (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (x 3))
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
  simp [partialDeriv, h.fderiv]

private theorem expC_le {x : E 4} (hx : x ∈ Metric.ball (0 : E 4) 1) : expC x ≤ Real.exp 1 := by
  have h1 : ‖x 3‖ ≤ ‖x‖ := PiLp.norm_apply_le x 3
  have h2 : ‖x‖ < 1 := by simpa using hx
  rw [Real.norm_eq_abs] at h1
  exact Real.exp_le_exp.mpr (by linarith [le_abs_self (x 3)])

private theorem abs_partialDeriv_expC_le {x : E 4} (hx : x ∈ Metric.ball (0 : E 4) 1)
    (j : Fin 4) : |partialDeriv j expC x| ≤ Real.exp 1 := by
  rw [partialDeriv_expC, abs_mul, Real.abs_exp]
  have hs : |(EuclideanSpace.single j (1 : ℝ) : E 4) 3| ≤ 1 := by
    fin_cases j <;> simp
  calc Real.exp (x 3) * |(EuclideanSpace.single j (1 : ℝ) : E 4) 3| ≤ Real.exp 1 * 1 :=
        mul_le_mul (expC_le hx) hs (abs_nonneg _) (Real.exp_pos 1).le
    _ = Real.exp 1 := mul_one _

theorem isStateSolution_influx_expC (Tf : ℝ) (U : ℝ → Fin 2 → ℝ) :
    IsStateSolution influxParams ![1, 1, 1, √2] (Metric.ball 0 1) Tf U expC
      (fun _ => expC) := by
  have hb : volume (Metric.ball (0 : E 4) 1) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 4) 1)) :=
    isFiniteMeasure_restrict.2 hb.ne
  have hQm : MeasurableSet (cylinder Tf (Metric.ball (0 : E 4) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have hQ : volume (cylinder Tf (Metric.ball (0 : E 4) 1)) < ⊤ := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top hb
  have : IsFiniteMeasure (volume.restrict (cylinder Tf (Metric.ball (0 : E 4) 1))) :=
    isFiniteMeasure_restrict.2 hQ.ne
  have hc : Continuous expC := contDiff_expC.continuous
  have hdc : ∀ j, Continuous (partialDeriv j expC) := fun j => by
    have h : partialDeriv j expC =
        fun x => Real.exp (x 3) * (EuclideanSpace.single j (1 : ℝ) : E 4) 3 :=
      funext (partialDeriv_expC j)
    rw [h]
    exact (Real.continuous_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).mul
      continuous_const
  have hL2 : MemLp expC 2 (volume.restrict (Metric.ball (0 : E 4) 1)) :=
    MemLp.of_bound hc.aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (show 0 < expC x from Real.exp_pos _)]
        exact expC_le hx)
  refine ⟨hL2, ⟨fun _ _ => memSobolevOn_zero_order hL2 (hc.locallyIntegrable.locallyIntegrableOn _),
    fun t _ => ?_⟩, ?_, fun j _ x => partialDeriv j expC x, fun j => ?_,
    ae_of_all _ fun _ j => isWeakDerivOn_of_contDiff _ contDiff_expC j, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · exact MemLp.of_bound (hc.comp continuous_snd).aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem hQm fun p hp => by
        change ‖expC p.2‖ ≤ Real.exp 1
        rw [Real.norm_eq_abs, abs_of_pos (show 0 < expC p.2 from Real.exp_pos _)]
        exact expC_le hp.2)
  · exact MemLp.of_bound ((hdc j).comp continuous_snd).aestronglyMeasurable (Real.exp 1)
      (ae_restrict_of_forall_mem hQm fun p hp => by
        rw [Real.norm_eq_abs]
        exact abs_partialDeriv_expC_le hp.2 j)
  · have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [drift_influxParams, partialDeriv_expC, Fin.sum_univ_four, expC, h2]

theorem not_isNoFluxWeakSolution_one (σ : Fin 4 → ℝ) (V : ℝ → E 4 → E 4) :
    ¬ IsNoFluxWeakSolution (Metric.ball (0 : E 4) 1) 1 σ V 0 (fun _ _ => 1) := fun h => by
  have key := integral_eq_integral_initial Metric.isBounded_ball measurableSet_ball h
    (t := 0) ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < volume.real (Metric.ball (0 : E 4) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [Pi.zero_apply, integral_zero, setIntegral_const, smul_eq_mul, mul_one] at key
  linarith

theorem isStateSolution_zeroParams_const {Ω : Set (E 4)} (hΩb : Bornology.IsBounded Ω)
    (Tf : ℝ) (σ : Fin 4 → ℝ) (U : ℝ → Fin 2 → ℝ) (c : ℝ) :
    IsStateSolution zeroParams σ Ω Tf U (fun _ => c) (fun _ _ => c) := by
  have h : (fun t x => drift zeroParams x (U t)) = (0 : ℝ → E 4 → E 4) := by
    funext t x
    exact drift_zeroParams x (U t)
  unfold IsStateSolution
  rw [h]
  exact isNoFluxWeakSolution_const hΩb Tf σ c

theorem not_isStateSolution_one (P : Params) (σ : Fin 4 → ℝ) (U : ℝ → Fin 2 → ℝ) :
    ¬ IsStateSolution P σ (Metric.ball (0 : E 4) 1) 1 U 0 (fun _ _ => 1) :=
  not_isNoFluxWeakSolution_one σ _

/-! ### The tracking cost -/

theorem cost_example :
    cost (Metric.ball (0 : E 4) 1) 1 1 1 1 0 0 (fun _ => ![1, 0]) = 1 / 2 := by
  norm_num [cost, setIntegral_const, measureReal_def, Real.volume_Ioo]

theorem cost_example_ne_zero :
    cost (Metric.ball (0 : E 4) 1) 1 1 1 1 0 0 (fun _ => ![1, 0]) ≠ 0 := by
  rw [cost_example]; norm_num

theorem cost_mismatch :
    cost (Metric.ball (0 : E 4) 1) 1 2 0 0 (fun _ _ => 0) (fun _ _ => 1) (fun _ => 0) =
      Real.pi ^ 2 / 2 := by
  have hΓ : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    rw [show (4 : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hs : √Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hvol : volume (Metric.ball (0 : E 4) 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [EuclideanSpace.volume_ball (Fin 4) 0 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hs, hΓ]
  have hQ : volume.real (cylinder 1 (Metric.ball (0 : E 4) 1)) = Real.pi ^ 2 / 2 := by
    rw [measureReal_def, cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  norm_num [cost, setIntegral_const, hQ]

theorem cost_mismatch_ne :
    cost (Metric.ball (0 : E 4) 1) 1 2 0 0 (fun _ _ => 0) (fun _ _ => 1) (fun _ => 0) ≠
      Real.pi ^ 2 := by
  rw [cost_mismatch]
  have := Real.pi_pos
  intro h
  nlinarith

end DomainsTest.Biology.CancerGenomics.ColonCancerFokkerPlanck
