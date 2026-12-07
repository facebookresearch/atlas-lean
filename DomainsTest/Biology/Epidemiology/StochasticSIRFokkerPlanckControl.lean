/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for the Fokker–Planck control model of a stochastic SIR epidemic, mostly on the unit
disc `B = B(0, 1)` of `ℝ²` (area `π`).

* `drift`: with the rates `b = 2`, `δ = 1/2`, `β = 4`, `γ = 1/3` at `(S, I) = (1/2, 1/4)`, the drift
  is `(71/60, 131/840)` under the controls `(α, η, v) = (1/5, 1/7, 1/3)` and `(5/4, 7/24)` without
  control.
* `controlBox` and `admissibleControls`: for the bounds `(1, 1/2, 1/4)`, the box contains
  `(1/2, 1/4, 1/8)`, its corner `(1, 1/2, 1/4)` and `0`, but not `(0, 0, 1/2)` or `(0, -1/10, 0)`;
  a constant control in the box is admissible for `M = 0` on `[0, 1]`, and so is a control equal
  to it on `[0, 1]` and leaving the box outside; the constant `(0, 0, 1/2)` is not admissible;
  the vaccination step from `0` to `1/4` at `t = 1/2` is admissible for `M = 1/4` but not for
  `M = 1/8`; raising both `η` and `v` by `1/4` is admissible for `M = 1/4` (the bound is on each
  component), while the `α` step by `1/2` is not admissible for `M = 1/4` nor the `η` step by
  `1/4` for `M = 1/8`; controls leaving the box only at `t = 0` or only at `t = 1`, or taking the
  vaccination value `1/4` only at `t = 0` or only at `t = 1` (for `M = 1/8`), are not admissible.
* `IsStateSolution`: the zero density is a state of every model; with birth rate `1/2`, the
  other rates `0`, the ramp control `(t, 2t, 3t)` and `σ_S² = S - v S² + 3`, `σ_I² = 5 - η I²`,
  the constant `1` is a state on `B` for `T = 1`, the drift flux `F f` balancing the diffusive
  flux `½ (∂ⱼσⱼ²) f` at every time; the constant `1` with initial density `0` is not a state, by
  conservation of mass (`integral_eq_integral_initial`).
* `cost`: on `B` with `T = 2`, `J = 2 + 6π` for `ℓ(w) = α`, `K = 3`, `G = 0`, `f(t) = t` and
  `U(t) = (t, 0, 0)`, `J = 10π` for `ℓ = K = 0`, `G = 5` and `f = 1`, and `J = 8π/3` for
  `ℓ = K = 0`, `G(x, t) = t` and `f(t) = t`.
* `hamiltonian`: on the disc `B((0, 1), 1/2)` (area `π/4`), with birth rate `2`, the other rates
  `0`, `σ_S² = 2 + η`, `σ_I² = 4`, `ℓ(w) = η + v`, `f = 2`, `∇q = (1/(2 - S), -3/I)`,
  `(∂₁²q, ∂₂²q) = (1, 2)` and `w = (0, 1/3, 1)`, `H = 4/3 - 43π/12`.
* `IsAdjointSolution`: `q(t) = 5t - 13` is an adjoint state of `G = 5`, `K = 3` on `[0, 2]` for
  every model, noise and control, also with the direction field equal to `1` at time `0` and to
  `0` at every other time (the weak form reads `Dq` only at times in `(t, T)`); `q = S` is a
  stationary adjoint state of the model with birth rate `3` and the other rates `0`, the
  vaccination ramp `v = t`, `G = 3 - t S`, `K = -S` and no noise; `q(t) = (1 + t) S` is an
  adjoint state of the same model with zero control,
  `G = S + 3 (1 + t)` and `K = -2S` on `[0, 1]`; a bump `φ` supported in `B̄(0, 1/2)` is a
  stationary adjoint state of the rates `(2, 1/2, 4, 1/3)`, the ramp control `(t, 2t, 3t)` and
  `σ_S² = S - v S² + 3`, `σ_I² = 5 - η I²`, with `G = F · ∇φ + ½ ∑ⱼ σⱼ² ∂ⱼ²φ` and `K = -φ`. The
  zero profile is not an adjoint state with the gradient field `(1, 0)`, nor with the second
  derivatives `1`, which are not its weak derivatives; the constant `-3` is not an adjoint state of
  `K = 3` and `G = t - 1/2` on `[0, 1]`, whose integral over `[1/2, 1]` is `1/8`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (cylinder IsWeakDerivOn MemCSobolev isWeakDerivOn_zero memCSobolev_zero memSobolevOn_zero_order
    sobolevNorm isWeakDerivOn_zero_self)
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal (integral_eq_integral_initial)
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

/-- Rates with pairwise distinct values: `b = 2`, `δ = 1/2`, `β = 4`, `γ = 1/3`. -/
noncomputable def P₁ : Params := ⟨2, 1 / 2, 4, 1 / 3⟩

/-- Birth only: `b = 1/2` and `δ = β = γ = 0`. -/
noncomputable def P₀ : Params := ⟨1 / 2, 0, 0, 0⟩

/-- Birth only: `b = 2` and `δ = β = γ = 0`. -/
noncomputable def P₂ : Params := ⟨2, 0, 0, 0⟩

/-- Birth only: `b = 3` and `δ = β = γ = 0`. -/
noncomputable def P₃ : Params := ⟨3, 0, 0, 0⟩

/-! ### The drift -/

theorem drift_P₁ :
    drift P₁ (WithLp.toLp 2 ![1 / 2, 1 / 4]) ![1 / 5, 1 / 7, 1 / 3] =
      WithLp.toLp 2 ![71 / 60, 131 / 840] := by
  ext i
  fin_cases i <;> norm_num [drift, P₁]

theorem drift_P₁_zero :
    drift P₁ (WithLp.toLp 2 ![1 / 2, 1 / 4]) 0 = WithLp.toLp 2 ![5 / 4, 7 / 24] := by
  ext i
  fin_cases i <;> norm_num [drift, P₁]

/-! ### Control box and admissible controls -/

/-- The bounds `(α_max, η_max, v_max) = (1, 1/2, 1/4)`. -/
noncomputable def ub₁ : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]

theorem mem_controlBox : ![1 / 2, 1 / 4, 1 / 8] ∈ controlBox ub₁ := by
  intro i
  fin_cases i <;> norm_num [ub₁]

theorem ub_mem_controlBox : ub₁ ∈ controlBox ub₁ := fun i => by
  fin_cases i <;> norm_num [ub₁]

theorem zero_mem_controlBox : (0 : Fin 3 → ℝ) ∈ controlBox ub₁ := fun i => by
  fin_cases i <;> norm_num [ub₁]

theorem not_mem_controlBox_vaccination : ![0, 0, 1 / 2] ∉ controlBox ub₁ := fun h => by
  have := (h 2).2
  norm_num [ub₁] at this

theorem not_mem_controlBox_neg : ![0, -1 / 10, 0] ∉ controlBox ub₁ := fun h => by
  have := (h 1).1
  norm_num at this

theorem const_mem_admissibleControls' :
    (fun _ => ![1 / 2, 1 / 4, 1 / 8]) ∈ admissibleControls 1 ub₁ 0 := by
  refine ⟨fun _ _ => mem_controlBox, fun i => ?_⟩
  rw [eVariationOn.constant_on]
  · exact zero_le
  · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl

/-- The control that is `w = (1/2, 1/4, 1/8)` on `[0, 1]` and `(5, 5, 5)` elsewhere. -/
noncomputable def offControl (t : ℝ) : Fin 3 → ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then ![1 / 2, 1 / 4, 1 / 8] else ![5, 5, 5]

theorem offControl_mem_admissibleControls : offControl ∈ admissibleControls 1 ub₁ 0 := by
  refine ⟨fun t ht => by simpa [offControl, ht] using mem_controlBox, fun i => ?_⟩
  rw [eVariationOn.constant_on]
  · exact zero_le
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    simp [offControl, hs, hs']

theorem const_not_mem_admissibleControls :
    (fun _ => ![0, 0, 1 / 2]) ∉ admissibleControls 1 ub₁ 1 := fun h =>
  not_mem_controlBox_vaccination (h.1 0 ⟨le_rfl, zero_le_one⟩)

/-- The vaccination step `v = 0` on `[0, 1/2]`, `v = 1/4` after. -/
noncomputable def stepControl (t : ℝ) : Fin 3 → ℝ := ![0, 0, if t ≤ 1 / 2 then 0 else 1 / 4]

theorem stepControl_not_mem_admissibleControls :
    stepControl ∉ admissibleControls 1 ub₁ (1 / 8) := fun h => by
  have h1 := eVariationOn.edist_le (fun t => stepControl t 2) (s := Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h2 := (h1.trans (h.2 2))
  simp only [stepControl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  norm_num [edist_dist, Real.dist_eq] at h2

theorem stepControl_mem_admissibleControls : stepControl ∈ admissibleControls 1 ub₁ (1 / 4) := by
  refine ⟨fun t _ => fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · norm_num [stepControl, ub₁]
    · norm_num [stepControl, ub₁]
    · simp only [stepControl, ub₁]
      split_ifs <;> norm_num
  · fin_cases i
    · rw [eVariationOn.constant_on]
      · exact zero_le
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl
    · rw [eVariationOn.constant_on]
      · exact zero_le
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl
    · have hmono : MonotoneOn (fun t => stepControl t 2) (Icc 0 1) := by
        intro s _ t _ hst
        simp only [stepControl, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        by_cases hs : s ≤ 1 / 2
        · by_cases ht : t ≤ 1 / 2
          · norm_num [hs, ht]
          · norm_num [hs, ht]
        · have ht : ¬ t ≤ 1 / 2 := fun ht => hs (hst.trans ht)
          norm_num [hs, ht]
      have h := hmono.eVariationOn_eq (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      rw [inter_self] at h
      simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
      rw [h]
      norm_num [stepControl]

/-! ### Calculus on the disc -/

private theorem mixedDeriv_single (j : Fin 2) (ψ : E 2 → ℝ) :
    mixedDeriv (Pi.single j 1) ψ = partialDeriv j ψ := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private theorem mixedDeriv_single_two (j : Fin 2) (ψ : E 2 → ℝ) :
    mixedDeriv (Pi.single j 2) ψ = partialDeriv j (partialDeriv j ψ) := by
  fin_cases j <;> simp [mixedDeriv, List.finRange_succ, Pi.single_apply]

private theorem setIntegral_mul_partialDeriv {Ω : Set (E 2)} {g ψ : E 2 → ℝ}
    (hg : ContDiff ℝ 1 g) (hψ : IsTestFunctionOn Ω ψ) (j : Fin 2) :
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

private theorem isTestFunctionOn_partialDeriv {Ω : Set (E 2)} {ψ : E 2 → ℝ}
    (hψ : IsTestFunctionOn Ω ψ) (j : Fin 2) : IsTestFunctionOn Ω (partialDeriv j ψ) :=
  ⟨(hψ.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,
    hψ.2.1.fderiv_apply (𝕜 := ℝ) _,
    (tsupport_fderiv_apply_subset ℝ _).trans hψ.2.2⟩

private theorem contDiff_partialDeriv {g : E 2 → ℝ} (hg : ContDiff ℝ 2 g) (j : Fin 2) :
    ContDiff ℝ 1 (partialDeriv j g) :=
  (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem isWeakDerivOn_of_contDiff (Ω : Set (E 2)) {g : E 2 → ℝ} (hg : ContDiff ℝ 1 g)
    (j : Fin 2) : IsWeakDerivOn Ω (Pi.single j 1) g (partialDeriv j g) := by
  have hsum : (∑ i, (Pi.single j 1 : Fin 2 → ℕ) i) = 1 := by
    fin_cases j <;> simp
  have hgc : Continuous fun x => fderiv ℝ g x (EuclideanSpace.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgc.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  rw [mixedDeriv_single, setIntegral_mul_partialDeriv hg hψ j, hsum, pow_one, neg_one_mul]

private theorem isWeakDerivOn_two_of_contDiff (Ω : Set (E 2)) {g : E 2 → ℝ}
    (hg : ContDiff ℝ 2 g) (j : Fin 2) :
    IsWeakDerivOn Ω (Pi.single j 2) g (partialDeriv j (partialDeriv j g)) := by
  have hsum : (∑ i, (Pi.single j 2 : Fin 2 → ℕ) i) = 2 := by
    fin_cases j <;> simp
  have h1 := contDiff_partialDeriv hg j
  have hgc : Continuous (partialDeriv j (partialDeriv j g)) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgc.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  rw [mixedDeriv_single_two, setIntegral_mul_partialDeriv (hg.of_le (by norm_num))
    (isTestFunctionOn_partialDeriv hψ j) j, setIntegral_mul_partialDeriv h1 hψ j, hsum]
  ring

private theorem partialDeriv_const (c : ℝ) (j : Fin 2) (x : E 2) :
    partialDeriv j (fun _ : E 2 => c) x = 0 := by
  simp [partialDeriv]

private theorem partialDeriv_comp_coord {g : ℝ → ℝ} {g' : ℝ} (i j : Fin 2) (x : E 2)
    (hg : HasDerivAt g g' (x i)) :
    partialDeriv j (fun y : E 2 => g (y i)) x = g' * (EuclideanSpace.single j (1 : ℝ) : E 2) i := by
  have h : HasFDerivAt (fun y : E 2 => g (y i))
      (g' • (EuclideanSpace.proj (𝕜 := ℝ) i : E 2 →L[ℝ] ℝ)) x :=
    hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  simp [partialDeriv, h.fderiv]

private theorem partialDeriv_coord (i j : Fin 2) (x : E 2) :
    partialDeriv j (fun y : E 2 => y i) x = (EuclideanSpace.single j (1 : ℝ) : E 2) i := by
  simpa using partialDeriv_comp_coord (g := id) i j x (hasDerivAt_id (x i))

private theorem finite_ball : volume (Metric.ball (0 : E 2) 1) < ⊤ := measure_ball_lt_top

private theorem finite_cylinder (T : ℝ) : volume (cylinder T (Metric.ball (0 : E 2) 1)) < ⊤ := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top finite_ball

private theorem volume_real_ball : volume.real (Metric.ball (0 : E 2) 1) = Real.pi := by
  have hΓ : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [measureReal_def, EuclideanSpace.volume_ball (Fin 2) 0 1]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hΓ,
    div_one, Real.sq_sqrt Real.pi_pos.le]
  exact ENNReal.toReal_ofReal Real.pi_pos.le

/-- A test function on `ℝ²` equal to `x₁` on the closed unit disc. -/
private theorem exists_coord_test : ∃ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ ∧
    ∀ x ∈ Metric.ball (0 : E 2) 1, ψ x = x 0 ∧ partialDeriv 0 ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => x 0 * φ x, ⟨?_, φ.hasCompactSupport.mul_left, subset_univ _⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul φ.contDiff
  · simp [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  · have hev : (fun y : E 2 => y 0 * φ y) =ᶠ[𝓝 x] fun y => y 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
    have h : HasFDerivAt (fun y : E 2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simp [partialDeriv, hev.fderiv_eq, h.fderiv]

/-- A test function on `ℝ²` equal to `1` on the closed unit disc. -/
private theorem exists_one_test : ∃ ψ : E 2 → ℝ, IsTestFunctionOn univ ψ ∧
    ∀ x ∈ Metric.ball (0 : E 2) 1, ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport, subset_univ _⟩,
    fun x hx => φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)⟩

/-- A test function on the open unit disc with integral `1`. -/
private theorem exists_unit_test : ∃ ψ : E 2 → ℝ, IsTestFunctionOn (Metric.ball (0 : E 2) 1) ψ ∧
    ∫ x in Metric.ball (0 : E 2) 1, ψ x = 1 := by
  let φ : ContDiffBump (0 : E 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ.normed volume, ⟨φ.contDiff_normed, φ.hasCompactSupport_normed, ?_⟩, ?_⟩
  · rw [φ.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (by norm_num)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · exact φ.integral_normed
    · have : x ∉ Function.support (φ.normed volume) := by
        rw [φ.support_normed_eq]
        exact fun h => hx (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) h)
      simpa using this

/-! ### States -/

theorem isStateSolution_zero (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (Ω : Set (E 2)) (T : ℝ) (U : ℝ → Fin 3 → ℝ) : IsStateSolution P σsq Ω T U 0 0 := by
  refine ⟨MemLp.zero, memCSobolev_zero 0 T Ω, MemLp.zero, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ _ => isWeakDerivOn_zero Ω _, fun ψ _ t _ => ?_⟩
  simp

/-- The ramp control `(α, η, v) = (t, 2t, 3t)`. -/
def rampControl (t : ℝ) : Fin 3 → ℝ := ![t, 2 * t, 3 * t]

/-- Squared noise intensities `σ_S² = S - v S² + 3` and `σ_I² = 5 - η I²`. -/
def σsq₀ (x : E 2) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0 - w 2 * x 0 ^ 2 + 3, 5 - w 1 * x 1 ^ 2]

private theorem partialDeriv_σsq₀_zero (c : ℝ) (x : E 2) :
    partialDeriv 0 (fun y : E 2 => y 0 - c * y 0 ^ 2 + 3) x = 1 - 2 * c * x 0 := by
  have hg : HasDerivAt (fun s : ℝ => s - c * s ^ 2 + 3) (1 - 2 * c * x 0) (x 0) := by
    have h := ((hasDerivAt_id' (x 0)).sub ((hasDerivAt_pow 2 (x 0)).const_mul c)).add_const 3
    convert h using 1
    push_cast
    ring
  have h := partialDeriv_comp_coord (g := fun s => s - c * s ^ 2 + 3) 0 0 x hg
  rw [h]
  simp

private theorem partialDeriv_σsq₀_one (c : ℝ) (x : E 2) :
    partialDeriv 1 (fun y : E 2 => 5 - c * y 1 ^ 2) x = -(2 * c * x 1) := by
  have hg : HasDerivAt (fun s : ℝ => 5 - c * s ^ 2) (-(2 * c * x 1)) (x 1) := by
    have h := ((hasDerivAt_pow 2 (x 1)).const_mul c).const_sub 5
    convert h using 1
    push_cast
    ring
  have h := partialDeriv_comp_coord (g := fun s => 5 - c * s ^ 2) 1 1 x hg
  rw [h]
  simp

theorem isStateSolution_one :
    IsStateSolution P₀ σsq₀ (Metric.ball 0 1) 1 rampControl (fun _ => 1) (fun _ _ => 1) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have : IsFiniteMeasure (volume.restrict (cylinder 1 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 1).ne
  refine ⟨memLp_const 1, ⟨fun _ _ => memSobolevOn_zero_order (memLp_const 1)
    (locallyIntegrableOn_const 1), fun t _ => ?_⟩, memLp_const 1, 0, fun _ => MemLp.zero,
    ae_of_all _ fun _ j => ?_, fun ψ _ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1)
      (contDiff_const (c := (1 : ℝ))) j
    rwa [show partialDeriv j (fun _ : E 2 => (1 : ℝ)) = 0 from
      funext fun x => partialDeriv_const 1 j x] at h
  · have hz : ∀ (τ : ℝ) (x : E 2), (∑ j : Fin 2, ((σsq₀ x (rampControl τ) j *
        (0 : Fin 2 → ℝ → E 2 → ℝ) j τ x +
          partialDeriv j (fun y => σsq₀ y (rampControl τ) j) x * 1) / 2 -
          drift P₀ x (rampControl τ) j * 1) * partialDeriv j ψ x) = 0 := by
      intro τ x
      have e0 : partialDeriv 0 (fun y => σsq₀ y (rampControl τ) 0) x =
          1 - 2 * (3 * τ) * x 0 := partialDeriv_σsq₀_zero (3 * τ) x
      have e1 : partialDeriv 1 (fun y => σsq₀ y (rampControl τ) 1) x =
          -(2 * (2 * τ) * x 1) := partialDeriv_σsq₀_one (2 * τ) x
      rw [Fin.sum_univ_two, e0, e1]
      simp [drift, P₀, rampControl]
      ring
    simp only [hz, integral_zero, sub_zero]

theorem not_isStateSolution_one (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) :
    ¬ IsStateSolution P σsq (Metric.ball (0 : E 2) 1) 1 U 0 (fun _ _ => 1) := fun h => by
  have key := integral_eq_integral_initial Metric.isBounded_ball measurableSet_ball h
    (t := 0) ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < volume.real (Metric.ball (0 : E 2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [Pi.zero_apply, integral_zero, setIntegral_const, smul_eq_mul, mul_one] at key
  linarith

/-! ### The cost -/

private theorem integral_Ioo_id_two : ∫ t in Ioo (0 : ℝ) 2, t = 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_id]
  norm_num

theorem cost_terminal :
    cost (fun w => w 0) (fun _ => 3) 0 (Metric.ball 0 1) 2 (fun t _ => t)
      (fun t => ![t, 0, 0]) = 2 + 6 * Real.pi := by
  simp only [cost, Matrix.cons_val_zero, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    integral_Ioo_id_two, setIntegral_const, volume_real_ball, smul_eq_mul]
  ring

theorem cost_running :
    cost (fun _ => 0) (fun _ => 0) (fun _ _ => 5) (Metric.ball 0 1) 2 (fun _ _ => 1)
      (fun _ => 0) = 10 * Real.pi := by
  have hQ : volume.real (cylinder 2 (Metric.ball (0 : E 2) 1)) = 2 * Real.pi := by
    rw [measureReal_def, cylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ENNReal.toReal_mul, ← measureReal_def, volume_real_ball]
    norm_num
  simp only [cost, integral_zero, zero_add, mul_one, setIntegral_const, hQ, smul_eq_mul]
  ring

/-! ### The Hamiltonian -/

/-- Squared noise intensities `σ_S² = 2 + η` and `σ_I² = 4`. -/
def σsqH (_ : E 2) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![2 + w 1, 4]

/-- The centre `(0, 1)` of the disc `B((0, 1), 1/2)`, on which `I > 1/2`. -/
noncomputable def cH : E 2 := WithLp.toLp 2 ![0, 1]

private theorem volume_real_ballH : volume.real (Metric.ball cH (1 / 2)) = Real.pi / 4 := by
  have hΓ : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [measureReal_def, EuclideanSpace.volume_ball (Fin 2) cH (1 / 2)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hΓ, div_one, Real.sq_sqrt Real.pi_pos.le]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem hamiltonian_example :
    hamiltonian P₂ σsqH (fun w => w 1 + w 2) (Metric.ball cH (1 / 2)) (fun _ => 2)
      ![fun x => 1 / (2 - x 0), fun x => -3 / x 1] ![fun _ => 1, fun _ => 2] ![0, 1 / 3, 1] =
        4 / 3 - 43 / 12 * Real.pi := by
  have hpt : ∀ x ∈ Metric.ball cH (1 / 2),
      (2 * ∑ j, drift P₂ x ![0, 1 / 3, 1] j *
          (![fun x : E 2 => 1 / (2 - x 0), fun x => -3 / x 1] : Fin 2 → E 2 → ℝ) j x +
        ∑ j, 2 * σsqH x ![0, 1 / 3, 1] j *
          (![fun _ => 1, fun _ => 2] : Fin 2 → E 2 → ℝ) j x / 2) = 43 / 3 := by
    intro x hx
    have hd : dist x cH < 1 / 2 := hx
    rw [dist_eq_norm] at hd
    have h0 : ‖(x - cH) 0‖ ≤ ‖x - cH‖ := PiLp.norm_apply_le _ 0
    have h1 : ‖(x - cH) 1‖ ≤ ‖x - cH‖ := PiLp.norm_apply_le _ 1
    have e0 : (x - cH) 0 = x 0 := by simp [cH]
    have e1 : (x - cH) 1 = x 1 - 1 := by simp [cH]
    rw [e0, Real.norm_eq_abs] at h0
    rw [e1, Real.norm_eq_abs] at h1
    have hne0 : 2 - x 0 ≠ 0 := by linarith [le_abs_self (x 0)]
    have hne1 : x 1 ≠ 0 := by linarith [neg_abs_le (x 1 - 1)]
    simp [Fin.sum_univ_two, drift, P₂, σsqH]
    field_simp
    ring
  rw [hamiltonian, setIntegral_congr_fun measurableSet_ball hpt, setIntegral_const,
    volume_real_ballH, smul_eq_mul]
  norm_num
  ring

/-! ### Adjoint states -/

private theorem sobolevNorm_zero_const_le {Ω : Set (E 2)} (c : ℝ) :
    sobolevNorm 0 2 Ω (fun _ => c) ≤
      volume.restrict Ω univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal |c| := by
  rw [sobolevNorm, MathlibExt.Analysis.PDE.CylinderSobolev.multiIndices_zero,
    Finset.sum_singleton]
  refine (iInf₂_le (fun _ => c) ⟨aestronglyMeasurable_const,
    isWeakDerivOn_zero_self (locallyIntegrableOn_const c)⟩).trans ?_
  exact eLpNorm_le_of_ae_bound aestronglyMeasurable_const (ae_of_all _ fun _ => le_of_eq (by
    rw [Real.norm_eq_abs]))

theorem memCSobolev_affine {T : ℝ} (α β : ℝ) :
    MemCSobolev 0 T (Metric.ball (0 : E 2) 1) (fun t _ => α + β * t) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  refine ⟨fun _ _ => memSobolevOn_zero_order (memLp_const _) (locallyIntegrableOn_const _),
    fun t _ => ?_⟩
  have hfin : volume.restrict (Metric.ball (0 : E 2) 1) univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |β * (s - t)|) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => ENNReal.ofReal |β * (s - t)| :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc 0 T))
    simpa using h
  have hlim := ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun s => ?_)
  have heq : ((fun _ : E 2 => α + β * s) - fun _ => α + β * t) = fun _ => β * (s - t) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact sobolevNorm_zero_const_le _

/-- The adjoint profile `q(t) = 5 t - 13` of the running penalty `G = 5` and terminal penalty
`K = 3` on `[0, 2]`. -/
theorem isAdjointSolution_affine (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) :
    IsAdjointSolution P σsq (Metric.ball 0 1) 2 U (fun _ => 3) (fun _ _ => 5)
      (fun t _ => -13 + 5 * t) 0 0 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder 2 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder 2 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 2).ne
  refine ⟨memLp_const 3, memCSobolev_affine (-13) 5, ?_, fun _ => MemLp.zero,
    fun _ => MemLp.zero, ae_of_all _ fun t j => ⟨?_, ?_⟩, fun ψ _ t ht => ?_⟩
  · have hcont : Continuous (Function.uncurry fun (t : ℝ) (_ : E 2) => -13 + 5 * t) := by
      change Continuous fun z : ℝ × E 2 => -13 + 5 * z.1
      fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable 13
      (ae_restrict_of_forall_mem hQm fun z hz => ?_)
    have h1 := hz.1.1
    have h2 := hz.1.2
    change ‖-13 + 5 * z.1‖ ≤ 13
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1)
      (contDiff_const (c := (-13 + 5 * t : ℝ))) j
    rwa [show partialDeriv j (fun _ : E 2 => (-13 + 5 * t : ℝ)) = 0 from
      funext fun x => partialDeriv_const _ j x] at h
  · have h := isWeakDerivOn_two_of_contDiff (Metric.ball (0 : E 2) 1)
      (contDiff_const (c := (-13 + 5 * t : ℝ))) j
    have h0 : partialDeriv j (fun _ : E 2 => (-13 + 5 * t : ℝ)) = 0 :=
      funext fun x => partialDeriv_const _ j x
    rw [h0, show partialDeriv j (0 : E 2 → ℝ) = 0 from
      funext fun x => partialDeriv_const 0 j x] at h
    exact h
  · have hlen : volume.real (Ioo t 2) = 2 - t := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [ht.2])]
    simp [integral_const_mul, hlen]
    ring

/-- The direction field `Dq = (1, 0)` of the adjoint profile `q = x₁`. -/
noncomputable def dirS (j : Fin 2) (_ : ℝ) (_ : E 2) : ℝ :=
  (EuclideanSpace.single j (1 : ℝ) : E 2) 0

/-- The vaccination ramp `(α, η, v) = (0, 0, t)`. -/
def rampV (t : ℝ) : Fin 3 → ℝ := ![0, 0, t]

/-- The stationary adjoint profile `q = x₁` of the drift `F = (3 - t S, 0)` (birth rate `3`,
vaccination ramp) with running penalty `G = 3 - t S`, terminal penalty `K = -x₁` and no noise. -/
theorem isAdjointSolution_coord :
    IsAdjointSolution P₃ (fun _ _ => 0) (Metric.ball 0 1) 1 rampV (fun x => -x 0)
      (fun τ x => 3 - τ * x 0) (fun _ x => x 0) dirS 0 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder 1 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder 1 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 1).ne
  have hcoord : ∀ x ∈ Metric.ball (0 : E 2) 1, |x 0| ≤ 1 := fun x hx => by
    have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h2 : ‖x‖ < 1 := by simpa using hx
    rw [Real.norm_eq_abs] at h1
    linarith
  have hc : ContDiff ℝ 2 fun x : E 2 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hL2 : MemLp (fun x : E 2 => x 0) 2 (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    MemLp.of_bound hc.continuous.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs]; exact hcoord x hx)
  refine ⟨hL2.neg, ⟨fun _ _ => memSobolevOn_zero_order hL2
    (hc.continuous.locallyIntegrable.locallyIntegrableOn _), fun t _ => ?_⟩, ?_,
    fun j => memLp_const _, fun _ => MemLp.zero, ae_of_all _ fun t j => ⟨?_, ?_⟩,
    fun ψ _ t ht => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · exact MemLp.of_bound (hc.continuous.comp continuous_snd).aestronglyMeasurable 1
      (ae_restrict_of_forall_mem hQm fun z hz => by
        rw [Real.norm_eq_abs]; exact hcoord z.2 hz.2)
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1) (hc.of_le (by norm_num)) j
    rwa [show partialDeriv j (fun x : E 2 => x 0) = dirS j t from
      funext fun x => partialDeriv_coord 0 j x] at h
  · have h := isWeakDerivOn_two_of_contDiff (Metric.ball (0 : E 2) 1) hc j
    have h0 : partialDeriv j (fun x : E 2 => x 0) = fun _ => dirS j t 0 :=
      funext fun x => partialDeriv_coord 0 j x
    rw [h0, show partialDeriv j (fun _ : E 2 => dirS j t 0) = 0 from
      funext fun x => partialDeriv_const _ j x] at h
    exact h
  · have hz : ∀ τ : ℝ, (∫ x in Metric.ball (0 : E 2) 1, ((3 - τ * x 0) * ψ x -
        ψ x * ∑ j, drift P₃ x (rampV τ) j * dirS j τ x + ∑ j, dirS j τ x *
          (partialDeriv j (fun y => (0 : Fin 2 → ℝ) j) x * ψ x +
            (0 : Fin 2 → ℝ) j * partialDeriv j ψ x) / 2)) = 0 := by
      intro τ
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
      simp only [Fin.sum_univ_two, dirS, drift, P₃, rampV, partialDeriv_const]
      simp
      ring
    simp only [Pi.zero_apply] at hz ⊢
    simp only [hz, integral_zero, sub_zero, neg_mul, integral_neg, neg_neg]

theorem not_isAdjointSolution_fakeGradient :
    ¬ IsAdjointSolution P₃ (fun _ _ => 0) (Metric.ball 0 1) 1 (fun _ => 0) (fun _ => 0)
      (fun _ _ => 3) (fun _ _ => 0) dirS 0 := fun h => by
  obtain ⟨-, -, -, -, -, hae, -⟩ := h
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 (by simp [Real.volume_Ioo])
  obtain ⟨t, ht⟩ := hae.exists
  obtain ⟨ψ, hψ, hone⟩ := exists_unit_test
  have key := (ht 0).1.2.2 ψ hψ
  simp [dirS, hone] at key

theorem not_isAdjointSolution_fakeHessian :
    ¬ IsAdjointSolution P₃ (fun _ _ => 0) (Metric.ball 0 1) 1 (fun _ => 0) (fun _ => 0) 0
      (fun _ _ => 0) 0 (fun _ _ _ => 1) := fun h => by
  obtain ⟨-, -, -, -, -, hae, -⟩ := h
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_restrict_neBot.2 (by simp [Real.volume_Ioo])
  obtain ⟨t, ht⟩ := hae.exists
  obtain ⟨ψ, hψ, hone⟩ := exists_unit_test
  have key := (ht 0).2.2.2 ψ hψ
  simp [hone] at key

theorem not_isAdjointSolution_oscillating :
    ¬ IsAdjointSolution P₃ (fun _ _ => 0) (Metric.ball 0 1) 1 (fun _ => 0) (fun _ => 3)
      (fun τ _ => τ - 1 / 2) (fun _ _ => -3) 0 0 := fun h => by
  obtain ⟨-, -, -, -, -, -, hweak⟩ := h
  obtain ⟨ψ, hψ, h1⟩ := exists_one_test
  have key := hweak ψ hψ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hI : ∫ x in Metric.ball (0 : E 2) 1, ψ x = Real.pi := by
    rw [setIntegral_congr_fun measurableSet_ball h1, setIntegral_const, volume_real_ball]
    simp
  have hτ : ∫ a in Ioo (2⁻¹ : ℝ) 1, (a - 2⁻¹) = 1 / 8 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x), integral_id]
    norm_num
  have hL : ∫ x in Metric.ball (0 : E 2) 1, -(3 * ψ x) = -(3 * Real.pi) := by
    rw [integral_neg, integral_const_mul, hI]
  have key2 : -(3 * Real.pi) = -(3 * Real.pi) - (∫ a in Ioo (2⁻¹ : ℝ) 1, (a - 2⁻¹)) * Real.pi := by
    simpa [integral_const_mul, integral_mul_const, hI, hL] using key
  rw [hτ] at key2
  linarith [Real.pi_pos]

/-! ### An adjoint state with diffusion -/

/-- The bump `φ` with `φ = 1` on `B(0, 1/4)` and support the closed disc `B̄(0, 1/2)`. -/
noncomputable def bump : ContDiffBump (0 : E 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem bump_test : IsTestFunctionOn (Metric.ball (0 : E 2) 1) bump :=
  ⟨bump.contDiff, bump.hasCompactSupport, by
    rw [bump.tsupport_eq]
    exact Metric.closedBall_subset_ball (by norm_num [bump])⟩

private theorem continuous_partialDeriv_bump (j : Fin 2) : Continuous (partialDeriv j bump) :=
  ((bump.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_partialDeriv_two_bump (j : Fin 2) :
    Continuous (partialDeriv j (partialDeriv j bump)) :=
  ((isTestFunctionOn_partialDeriv bump_test j).1.continuous_fderiv (n := ∞) (by simp)).clm_apply
    continuous_const

private theorem partialDeriv_mul {s ψ : E 2 → ℝ} (hs : Differentiable ℝ s)
    (hψ : Differentiable ℝ ψ) (j : Fin 2) (x : E 2) :
    partialDeriv j (fun y => s y * ψ y) x =
      partialDeriv j s x * ψ x + s x * partialDeriv j ψ x := by
  have h : fderiv ℝ (fun y => s y * ψ y) x = s x • fderiv ℝ ψ x + ψ x • fderiv ℝ s x :=
    ((hs x).hasFDerivAt.mul (hψ x).hasFDerivAt).fderiv
  simp only [partialDeriv, h]
  simp
  ring

private theorem integral_pair_eq_zero {g : E 2 → ℝ} (hg : ContDiff ℝ 1 g) (j : Fin 2) :
    ∫ x in Metric.ball (0 : E 2) 1, (g x * partialDeriv j (partialDeriv j bump) x +
      partialDeriv j bump x * partialDeriv j g x) = 0 := by
  have hT := isTestFunctionOn_partialDeriv bump_test j
  have hgc : Continuous (partialDeriv j g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => g x * partialDeriv j (partialDeriv j bump) x) :=
    (hg.continuous.mul (continuous_partialDeriv_two_bump j)).integrable_of_hasCompactSupport
      (hT.2.1.fderiv_apply (𝕜 := ℝ) _).mul_left
  have h2 : Integrable (fun x => partialDeriv j bump x * partialDeriv j g x) :=
    ((continuous_partialDeriv_bump j).mul hgc).integrable_of_hasCompactSupport
      hT.2.1.mul_right
  rw [integral_add h1.integrableOn h2.integrableOn, setIntegral_mul_partialDeriv hg hT j]
  simp only [mul_comm (partialDeriv j g _)]
  ring

private theorem contDiff_σsq₀ (w : Fin 3 → ℝ) (j : Fin 2) :
    ContDiff ℝ 1 fun y : E 2 => σsq₀ y w j := by
  have h0 : ContDiff ℝ 1 fun y : E 2 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 fun y : E 2 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fin_cases j
  · exact (h0.sub (contDiff_const.mul (h0.pow 2))).add contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul (h1.pow 2))

/-- The running penalty `G = F · ∇φ + ½ ∑ⱼ σⱼ² ∂ⱼ²φ` that makes the bump a stationary adjoint
state of `P₁`, `σsq₀` and the ramp control. -/
noncomputable def bumpG (τ : ℝ) (x : E 2) : ℝ :=
  ∑ j, drift P₁ x (rampControl τ) j * partialDeriv j bump x +
    ∑ j, σsq₀ x (rampControl τ) j * partialDeriv j (partialDeriv j bump) x / 2

theorem isAdjointSolution_bump :
    IsAdjointSolution P₁ σsq₀ (Metric.ball 0 1) 1 rampControl (fun x => -bump x) bumpG
      (fun _ x => bump x) (fun j _ x => partialDeriv j bump x)
      (fun j _ x => partialDeriv j (partialDeriv j bump) x) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder 1 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder 1 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 1).ne
  have hb : ∀ x : E 2, ‖(bump : E 2 → ℝ) x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
    exact bump.le_one
  have hL2 : MemLp (bump : E 2 → ℝ) 2 (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    MemLp.of_bound bump.continuous.aestronglyMeasurable 1 (ae_of_all _ hb)
  refine ⟨hL2.neg, ⟨fun _ _ => memSobolevOn_zero_order hL2
    (bump.continuous.locallyIntegrable.locallyIntegrableOn _), fun t _ => ?_⟩,
    MemLp.of_bound (bump.continuous.comp continuous_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z => hb z.2), fun j => ?_, fun j => ?_,
    ae_of_all _ fun t j => ⟨isWeakDerivOn_of_contDiff _ (bump.contDiff (n := 1)) j,
      isWeakDerivOn_two_of_contDiff _ (bump.contDiff (n := 2)) j⟩, fun ψ hψ t _ => ?_⟩
  · simp only [sub_self]
    simpa using tendsto_const_nhds
  · obtain ⟨C, hC⟩ := (continuous_partialDeriv_bump j).bounded_above_of_compact_support
      (bump_test.2.1.fderiv_apply (𝕜 := ℝ) _)
    exact MemLp.of_bound ((continuous_partialDeriv_bump j).comp continuous_snd).aestronglyMeasurable
      C (ae_of_all _ fun z => hC z.2)
  · obtain ⟨C, hC⟩ := (continuous_partialDeriv_two_bump j).bounded_above_of_compact_support
      ((isTestFunctionOn_partialDeriv bump_test j).2.1.fderiv_apply (𝕜 := ℝ) _)
    exact MemLp.of_bound
      ((continuous_partialDeriv_two_bump j).comp continuous_snd).aestronglyMeasurable C
      (ae_of_all _ fun z => hC z.2)
  · have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
    have hz : ∀ τ : ℝ, (∫ x in Metric.ball (0 : E 2) 1,
        (bumpG τ x * ψ x - ψ x * ∑ j, drift P₁ x (rampControl τ) j * partialDeriv j bump x +
          ∑ j, partialDeriv j bump x *
            (partialDeriv j (fun y => σsq₀ y (rampControl τ) j) x * ψ x +
              σsq₀ x (rampControl τ) j * partialDeriv j ψ x) / 2)) = 0 := by
      intro τ
      have hg : ∀ j, ContDiff ℝ 1 fun y => σsq₀ y (rampControl τ) j * ψ y := fun j =>
        (contDiff_σsq₀ _ j).mul (hψ.1.of_le (by simp))
      have hpt : ∀ x : E 2,
          bumpG τ x * ψ x - ψ x * ∑ j, drift P₁ x (rampControl τ) j * partialDeriv j bump x +
            ∑ j, partialDeriv j bump x *
              (partialDeriv j (fun y => σsq₀ y (rampControl τ) j) x * ψ x +
                σsq₀ x (rampControl τ) j * partialDeriv j ψ x) / 2 =
          ∑ j, ((σsq₀ x (rampControl τ) j * ψ x) * partialDeriv j (partialDeriv j bump) x +
            partialDeriv j bump x *
              partialDeriv j (fun y => σsq₀ y (rampControl τ) j * ψ y) x) / 2 := by
        intro x
        simp only [Fin.sum_univ_two, bumpG,
          partialDeriv_mul ((contDiff_σsq₀ _ _).differentiable (by simp)) hψd]
        ring
      simp only [hpt]
      rw [integral_finsetSum _ (fun j _ => ?_)]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [integral_div, integral_pair_eq_zero (hg j) j, zero_div]
      · have hT := isTestFunctionOn_partialDeriv bump_test j
        have hgc : Continuous (partialDeriv j fun y => σsq₀ y (rampControl τ) j * ψ y) :=
          ((hg j).continuous_fderiv (by simp)).clm_apply continuous_const
        have hA : Integrable (fun x => σsq₀ x (rampControl τ) j * ψ x *
            partialDeriv j (partialDeriv j bump) x) :=
          ((hg j).continuous.mul
            (continuous_partialDeriv_two_bump j)).integrable_of_hasCompactSupport
              (hT.2.1.fderiv_apply (𝕜 := ℝ) _).mul_left
        have hB : Integrable (fun x => partialDeriv j bump x *
            partialDeriv j (fun y => σsq₀ y (rampControl τ) j * ψ y) x) :=
          ((continuous_partialDeriv_bump j).mul hgc).integrable_of_hasCompactSupport
            hT.2.1.mul_right
        exact ((hA.add hB).div_const 2).integrableOn
    simp only [hz, integral_zero, sub_zero, neg_mul, integral_neg, neg_neg]

/-! ### A time-dependent adjoint state -/

private theorem sobolevNorm_zero_le_of_bound {g : E 2 → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x ∈ Metric.ball (0 : E 2) 1, |g x| ≤ C) :
    sobolevNorm 0 2 (Metric.ball (0 : E 2) 1) g ≤
      volume.restrict (Metric.ball (0 : E 2) 1) univ ^ (2 : ENNReal).toReal⁻¹ *
        ENNReal.ofReal C := by
  rw [sobolevNorm, MathlibExt.Analysis.PDE.CylinderSobolev.multiIndices_zero,
    Finset.sum_singleton]
  refine (iInf₂_le g ⟨hg.aestronglyMeasurable,
    isWeakDerivOn_zero_self (hg.locallyIntegrable.locallyIntegrableOn _)⟩).trans ?_
  exact eLpNorm_le_of_ae_bound hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
      rw [Real.norm_eq_abs]; exact hC x hx)

private theorem abs_coord_le {x : E 2} (hx : x ∈ Metric.ball (0 : E 2) 1) : |x 0| ≤ 1 := by
  have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have h2 : ‖x‖ < 1 := by simpa using hx
  rw [Real.norm_eq_abs] at h1
  linarith

theorem memCSobolev_growingCoord {T : ℝ} :
    MemCSobolev 0 T (Metric.ball (0 : E 2) 1) (fun t x => (1 + t) * x 0) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hc : Continuous fun x : E 2 => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  refine ⟨fun t _ => memSobolevOn_zero_order
    (MemLp.of_bound (continuous_const.mul hc).aestronglyMeasurable |1 + t|
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le hx))))
    ((continuous_const.mul hc).locallyIntegrable.locallyIntegrableOn _), fun t _ => ?_⟩
  have hfin : volume.restrict (Metric.ball (0 : E 2) 1) univ ^ (2 : ENNReal).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h0 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hcs : Continuous fun s : ℝ => ENNReal.ofReal |s - t| :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hcs.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc 0 T))
    simpa using h
  have hlim := ENNReal.Tendsto.const_mul h0 (Or.inr hfin)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (fun s => ?_)
  have heq : ((fun x : E 2 => (1 + s) * x 0) - fun x => (1 + t) * x 0) =
      fun x => (s - t) * x 0 := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  refine sobolevNorm_zero_le_of_bound (g := fun x => (s - t) * x 0) (continuous_const.mul hc)
    (fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le hx)

/-- The gradient field `((1 + t), 0)` of the adjoint profile `q(t) = (1 + t) x₁`. -/
noncomputable def gradGrowing (j : Fin 2) (t : ℝ) (_ : E 2) : ℝ :=
  (1 + t) * (EuclideanSpace.single j (1 : ℝ) : E 2) 0

/-- The adjoint profile `q(t) = (1 + t) x₁` of the drift `F = (3, 0)` (birth rate `3`, zero
control) with running penalty `G = x₁ + 3 (1 + t)`, terminal penalty `K = -2 x₁` on `[0, 1]` and
no noise. -/
theorem isAdjointSolution_growingCoord :
    IsAdjointSolution P₃ (fun _ _ => 0) (Metric.ball 0 1) 1 (fun _ => 0) (fun x => -(2 * x 0))
      (fun τ x => x 0 + 3 * (1 + τ)) (fun t x => (1 + t) * x 0) gradGrowing 0 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
    isFiniteMeasure_restrict.2 finite_ball.ne
  have hQm : MeasurableSet (cylinder 1 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (cylinder 1 (Metric.ball (0 : E 2) 1))) :=
    isFiniteMeasure_restrict.2 (finite_cylinder 1).ne
  have hc : Continuous fun x : E 2 => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcd : ∀ t : ℝ, ContDiff ℝ 2 fun x : E 2 => (1 + t) * x 0 := fun t =>
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hpd : ∀ (t : ℝ) (j : Fin 2), partialDeriv j (fun x : E 2 => (1 + t) * x 0) =
      gradGrowing j t := fun t j => funext fun x => by
    simpa [gradGrowing] using partialDeriv_comp_coord (g := fun s => (1 + t) * s) 0 j x
      ((hasDerivAt_id' (x 0)).const_mul (1 + t))
  refine ⟨MemLp.of_bound (continuous_const.mul hc).neg.aestronglyMeasurable 2
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        have := abs_coord_le hx
        norm_num
        linarith),
    memCSobolev_growingCoord, ?_, fun j => ?_, fun _ => MemLp.zero,
    ae_of_all _ fun t j => ⟨?_, ?_⟩, fun ψ _ t ht => ?_⟩
  · have hcont : Continuous (Function.uncurry fun (t : ℝ) (x : E 2) => (1 + t) * x 0) := by
      change Continuous fun z : ℝ × E 2 => (1 + z.1) * z.2 0
      exact (continuous_const.add continuous_fst).mul (hc.comp continuous_snd)
    refine MemLp.of_bound hcont.aestronglyMeasurable 2
      (ae_restrict_of_forall_mem hQm fun z hz => ?_)
    have h1 := hz.1.1
    have h2 := hz.1.2
    have h3 := abs_coord_le hz.2
    change ‖(1 + z.1) * z.2 0‖ ≤ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + z.1)]
    nlinarith [abs_nonneg (z.2 0)]
  · have hcont : Continuous (Function.uncurry (gradGrowing j)) := by
      change Continuous fun z : ℝ × E 2 => (1 + z.1) * (EuclideanSpace.single j (1 : ℝ) : E 2) 0
      exact (continuous_const.add continuous_fst).mul continuous_const
    refine MemLp.of_bound hcont.aestronglyMeasurable 2
      (ae_restrict_of_forall_mem hQm fun z hz => ?_)
    have h1 := hz.1.1
    have h2 := hz.1.2
    have hs : |(EuclideanSpace.single j (1 : ℝ) : E 2) 0| ≤ 1 := by
      fin_cases j <;> simp
    change ‖(1 + z.1) * (EuclideanSpace.single j (1 : ℝ) : E 2) 0‖ ≤ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + z.1)]
    nlinarith [abs_nonneg ((EuclideanSpace.single j (1 : ℝ) : E 2) 0)]
  · have h := isWeakDerivOn_of_contDiff (Metric.ball (0 : E 2) 1) ((hcd t).of_le (by norm_num)) j
    rwa [hpd t j] at h
  · have h := isWeakDerivOn_two_of_contDiff (Metric.ball (0 : E 2) 1) (hcd t) j
    rw [hpd t j, show partialDeriv j (gradGrowing j t) = 0 from
      funext fun x => partialDeriv_const _ j x] at h
    exact h
  · have hz : ∀ τ : ℝ, (∫ x in Metric.ball (0 : E 2) 1, ((x 0 + 3 * (1 + τ)) * ψ x -
        ψ x * ∑ j, drift P₃ x 0 j * gradGrowing j τ x + ∑ j, gradGrowing j τ x *
          (partialDeriv j (fun y => (0 : Fin 2 → ℝ) j) x * ψ x +
            (0 : Fin 2 → ℝ) j * partialDeriv j ψ x) / 2)) =
        ∫ x in Metric.ball (0 : E 2) 1, x 0 * ψ x := by
      intro τ
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Fin.sum_univ_two, gradGrowing, drift, P₃, partialDeriv_const]
      simp
      ring
    have hlen : volume.real (Ioo t 1) = 1 - t := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [ht.2])]
    simp only [Pi.zero_apply] at hz ⊢
    simp only [hz, setIntegral_const, hlen, smul_eq_mul]
    have e1 : ∫ x in Metric.ball (0 : E 2) 1, (1 + t) * x 0 * ψ x =
        (1 + t) * ∫ x in Metric.ball (0 : E 2) 1, x 0 * ψ x := by
      rw [← integral_const_mul]
      simp only [mul_assoc]
    have e2 : ∫ x in Metric.ball (0 : E 2) 1, -(2 * x 0) * ψ x =
        -(2 * ∫ x in Metric.ball (0 : E 2) 1, x 0 * ψ x) := by
      rw [← integral_const_mul, ← integral_neg]
      congr 1
      funext x
      ring
    rw [e1, e2]
    ring

/-! ### Review additions -/

/-- The running cost of the time-dependent penalty `G(x, t) = t` and density `f(t) = t` on `B`
over `[0, 2]`, with `ℓ = K = 0`: `J = π ∫₀² t² dt = 8π/3`. -/
theorem cost_running_time :
    cost (fun _ => 0) (fun _ => 0) (fun t _ => t) (Metric.ball 0 1) 2 (fun t _ => t)
      (fun _ => 0) = 8 / 3 * Real.pi := by
  have hprod : volume.restrict (cylinder 2 (Metric.ball (0 : E 2) 1)) =
      (volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Metric.ball (0 : E 2) 1)) := by
    rw [cylinder, Measure.volume_eq_prod, Measure.prod_restrict]
  have hI : ∫ t in Ioo (0 : ℝ) 2, t * t = 8 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [← sq, integral_pow]
    norm_num
  have hF := integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 2))
    (ν := volume.restrict (Metric.ball (0 : E 2) 1)) (fun t : ℝ => t * t) (fun _ : E 2 => (1 : ℝ))
  simp only [mul_one] at hF
  simp only [cost, integral_zero, zero_mul, zero_add]
  rw [hprod, hF, hI, setIntegral_const, volume_real_ball, smul_eq_mul, mul_one]

/-- The step `0 → 1/4` at `t = 1/2` has total variation `1/4` on `[0, 1]`. -/
private theorem eVariationOn_step :
    eVariationOn (fun t : ℝ => if t ≤ 1 / 2 then (0 : ℝ) else 1 / 4) (Icc 0 1) =
      ENNReal.ofReal (1 / 4) := by
  have hmono : MonotoneOn (fun t : ℝ => if t ≤ 1 / 2 then (0 : ℝ) else 1 / 4) (Icc 0 1) := by
    intro s _ t _ hst
    by_cases hs : s ≤ 1 / 2
    · by_cases ht : t ≤ 1 / 2
      · norm_num [hs, ht]
      · norm_num [hs, ht]
    · have ht : ¬ t ≤ 1 / 2 := fun ht => hs (hst.trans ht)
      norm_num [hs, ht]
  have h := hmono.eVariationOn_eq (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  rw [inter_self] at h
  rw [h]
  norm_num

/-- The control raising both `η` and `v` from `0` to `1/4` at `t = 1/2`. -/
noncomputable def twoStepControl (t : ℝ) : Fin 3 → ℝ :=
  ![0, if t ≤ 1 / 2 then 0 else 1 / 4, if t ≤ 1 / 2 then 0 else 1 / 4]

/-- Each component of `twoStepControl` has total variation `1/4`, so it is admissible for
`M = 1/4` although the variations sum to `1/2`. -/
theorem twoStepControl_mem_admissibleControls :
    twoStepControl ∈ admissibleControls 1 ub₁ (1 / 4) := by
  refine ⟨fun t _ => fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · norm_num [twoStepControl, ub₁]
    · simp only [twoStepControl, ub₁]
      split_ifs <;> norm_num
    · simp only [twoStepControl, ub₁]
      split_ifs <;> norm_num
  · fin_cases i
    · rw [eVariationOn.constant_on]
      · exact zero_le
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl
    · simp only [twoStepControl, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      exact eVariationOn_step.le
    · simp only [twoStepControl, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      exact eVariationOn_step.le

/-- The infectivity step `α = 0` on `[0, 1/2]`, `α = 1/2` after, in the box on `[0, 1]`. -/
noncomputable def alphaStep (t : ℝ) : Fin 3 → ℝ := ![if t ≤ 1 / 2 then 0 else 1 / 2, 0, 0]

/-- `alphaStep` stays in the box but its `α` component varies by `1/2 > 1/4`. -/
theorem alphaStep_not_mem_admissibleControls :
    alphaStep ∉ admissibleControls 1 ub₁ (1 / 4) := fun h => by
  have h1 := eVariationOn.edist_le (fun t => alphaStep t 0) (s := Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h2 := h1.trans (h.2 0)
  simp only [alphaStep, Matrix.cons_val_zero] at h2
  norm_num [edist_dist, Real.dist_eq] at h2

/-- The removal step `η = 0` on `[0, 1/2]`, `η = 1/4` after, in the box on `[0, 1]`. -/
noncomputable def etaStep (t : ℝ) : Fin 3 → ℝ := ![0, if t ≤ 1 / 2 then 0 else 1 / 4, 0]

/-- `etaStep` stays in the box but its `η` component varies by `1/4 > 1/8`. -/
theorem etaStep_not_mem_admissibleControls :
    etaStep ∉ admissibleControls 1 ub₁ (1 / 8) := fun h => by
  have h1 := eVariationOn.edist_le (fun t => etaStep t 1) (s := Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h2 := h1.trans (h.2 1)
  simp only [etaStep, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
  norm_num [edist_dist, Real.dist_eq] at h2

/-- A control leaving the box only at `t = 0` is not admissible. -/
theorem leaveAtZero_not_mem_admissibleControls :
    (fun t : ℝ => if t = 0 then (![2, 0, 0] : Fin 3 → ℝ) else 0) ∉ admissibleControls 1 ub₁ 5 :=
  fun h => by
    have := (h.1 0 ⟨le_rfl, zero_le_one⟩ 0).2
    norm_num [ub₁] at this

/-- A control leaving the box only at `t = T = 1` is not admissible. -/
theorem leaveAtOne_not_mem_admissibleControls :
    (fun t : ℝ => if t = 1 then (![2, 0, 0] : Fin 3 → ℝ) else 0) ∉ admissibleControls 1 ub₁ 5 :=
  fun h => by
    have := (h.1 1 ⟨zero_le_one, le_rfl⟩ 0).2
    norm_num [ub₁] at this

/-- A vaccination value `1/4` only at `t = 0` counts in the variation on `[0, 1]`. -/
theorem jumpAtZero_not_mem_admissibleControls :
    (fun t : ℝ => (![0, 0, if t = 0 then 1 / 4 else 0] : Fin 3 → ℝ)) ∉
      admissibleControls 1 ub₁ (1 / 8) := fun h => by
  have h1 := eVariationOn.edist_le (fun t : ℝ => (![0, 0, if t = 0 then 1 / 4 else 0] :
      Fin 3 → ℝ) 2) (s := Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h2 := h1.trans (h.2 2)
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  norm_num [edist_dist, Real.dist_eq] at h2

/-- A vaccination value `1/4` only at `t = T = 1` counts in the variation on `[0, 1]`. -/
theorem jumpAtOne_not_mem_admissibleControls :
    (fun t : ℝ => (![0, 0, if t = 1 then 1 / 4 else 0] : Fin 3 → ℝ)) ∉
      admissibleControls 1 ub₁ (1 / 8) := fun h => by
  have h1 := eVariationOn.edist_le (fun t : ℝ => (![0, 0, if t = 1 then 1 / 4 else 0] :
      Fin 3 → ℝ) 2) (s := Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have h2 := h1.trans (h.2 2)
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  norm_num [edist_dist, Real.dist_eq] at h2

/-- The direction field equal to `1` at time `0` and to `0` at every other time. -/
noncomputable def junkDq (_ : Fin 2) (τ : ℝ) (_ : E 2) : ℝ := if τ = 0 then 1 else 0

/-- The adjoint profile `q(t) = 5 t - 13` of `isAdjointSolution_affine`, with a direction field
that differs from `0` only at time `0`: the weak form reads `Dq` only at times in `(t, T)`. -/
theorem isAdjointSolution_affine_junk (P : Params) (σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ)
    (U : ℝ → Fin 3 → ℝ) :
    IsAdjointSolution P σsq (Metric.ball 0 1) 2 U (fun _ => 3) (fun _ _ => 5)
      (fun t _ => -13 + 5 * t) junkDq 0 := by
  obtain ⟨hK, hC, hq, -, hD2, hae, hweak⟩ := isAdjointSolution_affine P σsq U
  have hQm : MeasurableSet (cylinder 2 (Metric.ball (0 : E 2) 1)) :=
    measurableSet_Ioo.prod measurableSet_ball
  refine ⟨hK, hC, hq, fun j => ?_, hD2, ?_, fun ψ hψ t ht => ?_⟩
  · refine MemLp.zero.ae_eq (ae_restrict_of_forall_mem hQm fun z hz => ?_)
    change (0 : ℝ) = junkDq j z.1 z.2
    simp [junkDq, hz.1.1.ne']
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI j
    have e : junkDq j t = 0 := funext fun _ => by simp [junkDq, htI.1.ne']
    rw [e]
    exact ht j
  · rw [hweak ψ hψ t ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have hτ0 : τ ≠ 0 := (lt_of_le_of_lt ht.1 hτ.1).ne'
    simp [junkDq, hτ0]

end DomainsTest.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
