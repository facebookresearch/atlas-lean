/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the multiphase glioma–acidity model

Non-vacuity witnesses for the parameter structure, the positivity conditions (with equal and with
unequal drag coefficients), the reaction-term hypotheses, admissible total fluxes, admissible
initial data and weak solutions, and the projection from weak solutions with a dual time
derivative and an `L²` initial trace to weak solutions. The weak-solution witness is degenerate:
a constant state in the closed state set, with zero reaction terms and zero total flux.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn IsTestFunctionOn)
open Domains.Biology.CancerGenomics.MultiphaseGliomaAcidity

/-- Equal drag coefficients and unit pressure parameters. -/
noncomputable def equalDrag : Params where
  Kcm := 1
  Kcn := 1
  Kmn := 1
  αc := 1
  αm := 1
  θ := 1
  hmax := 1
  χ := 1
  Dh := 1
  Kcm_pos := one_pos
  Kcn_pos := one_pos
  Kmn_pos := one_pos
  αc_pos := one_pos
  αm_pos := one_pos
  θ_pos := one_pos
  hmax_pos := one_pos
  χ_pos := one_pos
  Dh_pos := one_pos

/-- `K_cm = K_cn = 1 < K_mn = 2` (so `ε_c = 0`, `ε_m = 1`), `α_c = 4`, `α_m = θ = 1`. -/
noncomputable def unequalDrag : Params where
  Kcm := 1
  Kcn := 1
  Kmn := 2
  αc := 4
  αm := 1
  θ := 1
  hmax := 1
  χ := 1
  Dh := 1
  Kcm_pos := one_pos
  Kcn_pos := one_pos
  Kmn_pos := two_pos
  αc_pos := by norm_num
  αm_pos := one_pos
  θ_pos := one_pos
  hmax_pos := one_pos
  χ_pos := one_pos
  Dh_pos := one_pos

theorem equalDrag_ordered : equalDrag.Ordered := ⟨le_rfl, le_rfl⟩

theorem unequalDrag_ordered : unequalDrag.Ordered := by
  refine ⟨le_rfl, ?_⟩
  change (1 : ℝ) ≤ 2
  norm_num

theorem unequalDrag_Kcn_eq : unequalDrag.Kcn = unequalDrag.Kcm := rfl

theorem equalDrag_eps : equalDrag.epsC = 0 ∧ equalDrag.epsM = 0 := by
  simp [Params.epsC, Params.epsM, equalDrag]

theorem unequalDrag_eps : unequalDrag.epsC = 0 ∧ unequalDrag.epsM = 1 := by
  simp [Params.epsC, Params.epsM, unequalDrag]
  norm_num

/-- With equal drags, `q₁(y) = 16 - y²` and `q₂(y) = 16 (1 + y) - (1 - y)²`. -/
theorem equalDrag_positivity : equalDrag.PositivityConditions := by
  obtain ⟨h1, h2⟩ := equalDrag_eps
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Params.posPoly1, h1, h2]
    simp only [equalDrag]
    nlinarith [hy.1, hy.2]
  · simp only [Params.posPoly2, h1, h2]
    simp only [equalDrag]
    nlinarith [hy.1, hy.2]

/-- With `ε_c = 0`, `ε_m = 1`, `α_c = 4`, `α_m = θ = 1`: `q₁(y) = 128 - 9 y²` and
`q₂(y) = 4 (1 + y)(32 - 16 y - 2 (1 - y)²) - (1 - y)² (1 + 2 y)²`. -/
theorem unequalDrag_positivity : unequalDrag.PositivityConditions := by
  obtain ⟨h1, h2⟩ := unequalDrag_eps
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [Params.posPoly1, h1, h2]
    simp only [unequalDrag]
    nlinarith [hy.1, hy.2]
  · simp only [Params.posPoly2, h1, h2]
    simp only [unequalDrag]
    obtain ⟨hy0, hy1⟩ := hy
    have hb : (1 - y) * (1 + 2 * y) ≤ 2 := by nlinarith
    have hb0 : 0 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), mul_le_mul hb hb hb0 (by norm_num)]

theorem equalDrag_detPtilde_pos : 0 < equalDrag.detPtilde (1 / 3) (1 / 3) :=
  equalDrag.detPtilde_pos equalDrag_ordered equalDrag_positivity (by norm_num) (by norm_num)
    (by norm_num)

theorem equalDrag_mobility_signs :
    0 ≤ equalDrag.aCC (1 / 2) (1 / 4) ∧ equalDrag.aCM (1 / 2) (1 / 4) ≤ 0 ∧
      equalDrag.aMC (1 / 2) (1 / 4) ≤ 0 ∧ 0 ≤ equalDrag.aMM (1 / 2) (1 / 4) :=
  equalDrag.mobility_signs equalDrag_ordered (by norm_num) (by norm_num) (by norm_num)

/-- The point `(1/3, 1/3, 1)` lies in the open state set, and `(1, 0, 0)` in its closure. -/
theorem openState_mem : ((1 : ℝ) / 3, (1 : ℝ) / 3, (1 : ℝ)) ∈ openState := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem closedState_mem_closure : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ closure openState := by
  rw [closure_openState]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The open unit ball of `ℝ¹`, the interval `(-1, 1)`, is open, connected and bounded, and near
each boundary point `x` it is the part of the ball `B(x, 1)` strictly below the graph of the
constant function `1` in the direction `e = x`. -/
theorem unitBall_lipschitzDomain :
    IsOpen (Metric.ball (0 : E 1) 1) ∧ IsConnected (Metric.ball (0 : E 1) 1) ∧
      Bornology.IsBounded (Metric.ball (0 : E 1) 1) ∧
      ∀ x ∈ frontier (Metric.ball (0 : E 1) 1), ∃ r > 0, ∃ e : E 1, ‖e‖ = 1 ∧
        ∃ (L : NNReal) (γ : E 1 → ℝ), LipschitzWith L γ ∧
          Metric.ball (0 : E 1) 1 ∩ Metric.ball x r =
            {y ∈ Metric.ball x r | inner ℝ y e < γ (y - inner ℝ y e • e)} := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : E 1) 1).isConnected
    (Metric.nonempty_ball.2 one_pos), Metric.isBounded_ball, ?_⟩
  intro x hx
  rw [frontier_ball (0 : E 1) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  refine ⟨1, one_pos, x, hx, 0, fun _ => 1, LipschitzWith.const 1, ?_⟩
  have key : ∀ z : E 1, ‖z‖ = |z 0| := by
    intro z
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hx0 : |x 0| = 1 := by rw [← key]; exact hx
  ext y
  have hin : inner ℝ y x = y 0 * x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [mul_comm]
  have hd : dist y x = |y 0 - x 0| := by
    rw [dist_eq_norm, key]
    simp
  have hmem : y ∈ {y ∈ Metric.ball x 1 |
        inner ℝ y x < (fun _ : E 1 => (1 : ℝ)) (y - inner ℝ y x • x)} ↔
      |y 0 - x 0| < 1 ∧ y 0 * x 0 < 1 := by
    change (y ∈ Metric.ball x 1 ∧ inner ℝ y x < 1) ↔ _
    rw [Metric.mem_ball, hd, hin]
  rw [mem_inter_iff, hmem, Metric.mem_ball, Metric.mem_ball, dist_zero_right, hd, key]
  rcases (abs_eq zero_le_one).1 hx0 with h | h <;> rw [h] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> simp only [abs_lt] at h1 h2 <;> refine ⟨?_, ?_⟩ <;>
    simp only [abs_lt] <;> (try constructor) <;> linarith

/-- Zero reaction terms are admissible. -/
theorem reactionHypotheses_zero : ReactionHypotheses (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  lipschitz_c := ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  lipschitz_m := ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  lipschitz_h := ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
  fc_nonneg := fun _ _ _ => le_rfl
  fm_nonneg := fun _ _ _ => le_rfl
  add_nonpos := fun _ _ _ => by norm_num
  fh_nonneg := fun _ _ _ => le_rfl

/-- Linear decay `f_c = -u_c`, `f_m = -u_m`, `f_h = -h` is admissible. -/
theorem reactionHypotheses_decay :
    ReactionHypotheses (fun v => -v.1) (fun v => -v.2.1) (fun v => -v.2.2) where
  lipschitz_c := ⟨1, LipschitzWith.prod_fst.neg.lipschitzOnWith⟩
  lipschitz_m := ⟨1 * 1, (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).neg.lipschitzOnWith⟩
  lipschitz_h := ⟨1 * 1, (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).neg.lipschitzOnWith⟩
  fc_nonneg := fun _ _ h => by simp [h]
  fm_nonneg := fun _ _ h => by simp [h]
  add_nonpos := fun v hv _ => by have := hv.1; have := hv.2.1; linarith
  fh_nonneg := fun _ _ h => by simp [h]

/-- The zero total flux is admissible on every set. -/
theorem totalFluxAdmissible_zero {N : ℕ} (Ω : Set (E N)) :
    TotalFluxAdmissible Ω (fun _ _ _ => 0) := by
  refine ⟨fun T _ i => MemLp.zero, ae_of_all _ fun t => ⟨fun i => MemLp.zero, ?_⟩⟩
  intro φ Dφ _ _
  simp

/-- On a set of finite measure, constant data in the closed state set are admissible. -/
theorem isInitialDatum_const {N : ℕ} {Ω : Set (E N)} (hΩ : volume Ω ≠ ⊤) {a b c : ℝ}
    (habc : (a, b, c) ∈ closedState) :
    IsInitialDatum Ω (fun _ => a) (fun _ => b) (fun _ => c) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  exact ⟨memLp_top_const a, memLp_top_const b, memLp_const c, ae_of_all _ fun _ => habc⟩

/-- A constant has weak partial derivative `0` on every set. -/
theorem isWeakPartialDerivOn_const {N : ℕ} (Ω : Set (E N)) (i : Fin N) (a : ℝ) :
    IsWeakPartialDerivOn Ω i (fun _ => a) (fun _ => 0) := by
  intro φ hφ
  obtain ⟨hs, hc, hsub⟩ := hφ
  simp only [zero_mul, integral_zero, neg_zero]
  have hzero : ∀ x ∉ Ω, a * partialDeriv i φ x = 0 := by
    intro x hx
    have hnot : x ∉ Function.support (fderiv ℝ φ) := fun h => hx (hsub (support_fderiv_subset ℝ h))
    rw [Function.notMem_support] at hnot
    simp [partialDeriv, hnot]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_const_mul]
  have hdiff : Differentiable ℝ φ := hs.differentiable (by simp)
  have hcont : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E N => (1 : ℝ)) (g := φ) (v := EuclideanSpace.single i (1 : ℝ))
    (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hc _))
    (by simpa using hs.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simp only [one_mul] at hibp
  simp [partialDeriv, hibp]

/-- The integral over `(0, ∞)` of the derivative of a smooth compactly supported `ψ` is `-ψ(0)`. -/
theorem integral_Ioi_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ t in Ioi (0 : ℝ), deriv ψ t = -ψ 0 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt ψ (deriv ψ x) x :=
    fun x _ => ((hψ.differentiable (by simp)) x).hasDerivAt
  have hint : IntegrableOn (deriv ψ) (Ioi 0) :=
    ((hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv).integrableOn
  have ht : Tendsto ψ atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with t htR
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    linarith [le_abs_self t]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hψ.continuous.continuousWithinAt hd hint ht]
  ring

/-- **Constant weak solution.** On a set of finite measure, a constant state in the closed state
set with zero reaction terms and zero total flux is a weak solution (a degenerate witness). -/
theorem isWeakSolution_const {N : ℕ} (p : Params) {Ω : Set (E N)} (hΩ : volume Ω ≠ ⊤)
    {a b c : ℝ} (habc : (a, b, c) ∈ closedState) :
    IsWeakSolution p Ω (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0)
      (fun _ => a) (fun _ => b) (fun _ => c) (fun _ _ => a) (fun _ _ => b) (fun _ _ => c)
      (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  have hcyl : ∀ T : ℝ, IsFiniteMeasure
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict Ω)) := by
    intro T
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    infer_instance
  have hwd := fun i => isWeakPartialDerivOn_const Ω i
  refine ⟨ae_of_all _ fun _ => habc, fun T _ => ?_, ae_of_all _ fun t => ?_, ?_⟩
  · have := hcyl T
    exact ⟨memLp_const a, memLp_const b, memLp_const c,
      fun i => ⟨memLp_const 0, memLp_const 0, memLp_const 0⟩⟩
  · exact ⟨⟨memLp_const a, fun i => ⟨memLp_const 0, hwd i a⟩⟩,
      ⟨memLp_const b, fun i => ⟨memLp_const 0, hwd i b⟩⟩,
      ⟨memLp_const c, fun i => ⟨memLp_const 0, hwd i c⟩⟩⟩
  · intro φ Dφ _ _ ψ hψ hc
    have hI := integral_Ioi_deriv hψ hc
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Params.fluxC, Params.fluxM, Params.gradPressureC, Params.gradPressureM,
        integral_mul_const, hI]

/-- A weak solution with a dual time derivative and an `L²` initial trace is a weak solution. -/
example {N : ℕ} (p : Params) (Ω : Set (E N)) (fc fm fh : ℝ × ℝ × ℝ → ℝ)
    (J : ℝ → Fin N → E N → ℝ) (uc0 um0 h0 : E N → ℝ) (uc um h : ℝ → E N → ℝ)
    (Duc Dum Dh : ℝ → Fin N → E N → ℝ)
    (hs : IsDualWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh) :
    IsWeakSolution p Ω fc fm fh J uc0 um0 h0 uc um h Duc Dum Dh :=
  hs.1

end DomainsTest.Biology.CancerGenomics.MultiphaseGliomaAcidity

end
