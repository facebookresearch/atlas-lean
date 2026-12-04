/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SparsePhaseFieldControl
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the sparse optimal control model of a viscous Cahn–Hilliard tumour system

Non-vacuity witnesses on the unit ball of `ℝ³` with `T = 1`, `α = β = χ = 1`, the logarithmic
potential `F₁`, `F₂ = 0`, a constant proliferation function `P = p ≥ 0`, `h = 1` and zero initial
data. The joint witness for the hypotheses of the second-order theorem is degenerate: the control
`u = 0` (with `p = 0`), its state, its adjoint state and the multiplier are all zero, the targets
are zero, and the critical cone is `{0}` (the situation of the source's Remark 3.5). A strong
solution for a nonzero constant control (`u = (p, p)` with zero state) is also given.
-/

open MeasureTheory Filter Topology Set
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControl

/-- The unit ball of `ℝ³` is a smooth bounded domain, with defining function `‖x‖² - 1`. -/
theorem isSmoothBoundedDomain_ball : IsSmoothBoundedDomain (Metric.ball (0 : E 3) 1) := by
  refine ⟨Metric.isBounded_ball,
    (convex_ball (0 : E 3) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩,
    fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · ext x
    simp only [Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      nlinarith [norm_nonneg x]
  · intro x hx h0
    have hd : HasFDerivAt (fun y : E 3 => ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv] at h0
    have h1 := congrArg (fun L : E 3 →L[ℝ] ℝ => L x) h0
    have h2 : (2 : ℝ) * ‖x‖ ^ 2 = 0 := by simpa [real_inner_self_eq_norm_sq] using h1
    have h3 : ‖x‖ ^ 2 - 1 = 0 := hx
    linarith

/-- The zero function is continuous from `[0, T]` into `L²(Ω)`. -/
theorem isL2ContinuousOn_zero (Ω : Set (E 3)) (T : ℝ) : IsL2ContinuousOn Ω T (fun _ _ => 0) :=
  ⟨fun _ _ => MemLp.zero', fun _ _ => by
    simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds⟩

/-- The zero trajectory is a parabolic trajectory on every cylinder. -/
theorem isParabolicTrajectory_zero (Ω : Set (E 3)) (T : ℝ) :
    IsParabolicTrajectory Ω T (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  weakTimeDeriv := ⟨MemLp.zero', MemLp.zero', fun ψ _ => by simp⟩
  laplacian_memLp := MemLp.zero'
  neumann := ae_of_all _ fun _ =>
    ⟨MemLp.zero', MemLp.zero', fun _ _ => 0, fun _ => ⟨MemLp.zero', fun _ _ => by simp⟩,
      fun _ _ _ => by simp⟩
  h1Continuous := ⟨isL2ContinuousOn_zero Ω T, fun _ _ _ => 0,
    fun _ => ⟨fun _ _ _ _ => by simp, isL2ContinuousOn_zero Ω T⟩⟩

/-- The zero trajectory is a phase-field trajectory on every cylinder. -/
theorem isPhaseTrajectory_zero (Ω : Set (E 3)) (T : ℝ) :
    IsPhaseTrajectory Ω T (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  parabolic := isParabolicTrajectory_zero Ω T
  bounded := ⟨0, ae_of_all _ fun _ => by simp⟩
  timeDeriv_gradient := ⟨fun _ _ _ => 0, fun _ => ⟨MemLp.zero', ae_of_all _ fun _ _ _ => by simp⟩⟩
  continuousOn := continuousOn_const

/-- The zero function lies in `H¹(Ω)`. -/
theorem memH1On_zero (Ω : Set (E 3)) : MemH1On Ω (fun _ => 0) :=
  ⟨MemLp.zero', fun _ => ⟨fun _ => 0, MemLp.zero', fun _ _ => by simp⟩⟩

/-- Every iterated derivative of a constant function is bounded by the absolute value of the
constant. -/
theorem abs_iteratedDeriv_const_le (c : ℝ) (k : ℕ) (r : ℝ) :
    |iteratedDeriv k (fun _ : ℝ => c) r| ≤ |c| := by
  rcases k with _ | k
  · simp
  · rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, deriv_const',
      Function.iterate_fixed (f := deriv) (x := fun _ : ℝ => (0 : ℝ)) (deriv_const' (0 : ℝ)) k]
    simp

/-- The example system: the unit ball of `ℝ³`, `T = 1`, `α = β = χ = 1`, `F₁ = logPotential`,
`F₂ = 0`, `P = p` constant, `h = 1`, zero initial data and control bounds `-1 ≤ uᵢ ≤ 1`. -/
noncomputable def exampleSystem (p : ℝ) : SystemData where
  Ω := Metric.ball 0 1
  T := 1
  α := 1
  β := 1
  χ := 1
  F₁ := logPotential
  F₂ := fun _ => 0
  P := fun _ => p
  h := fun _ _ => 1
  μ₀ := fun _ => 0
  φ₀ := fun _ => 0
  σ₀ := fun _ => 0
  uLow := fun _ => -1
  uHigh := fun _ => 1

/-- Non-vacuity of (A1)–(A5): the example system satisfies them for every `p ≥ 0`. -/
theorem exampleSystem_assumptions {p : ℝ} (hp : 0 ≤ p) : (exampleSystem p).Assumptions where
  domain := isSmoothBoundedDomain_ball
  T_pos := one_pos
  α_pos := one_pos
  β_pos := one_pos
  χ_pos := one_pos
  F₁_singular := isSingularPotential_logPotential
  F₂_contDiff := contDiff_const
  F₂_lipschitz := ⟨0, by
    change LipschitzWith 0 (deriv fun _ : ℝ => (0 : ℝ))
    rw [deriv_const']
    exact LipschitzWith.const 0⟩
  P_contDiff := contDiff_const
  P_nonneg := fun _ => hp
  P_bounded := fun k _ => ⟨|p|, abs_iteratedDeriv_const_le p k⟩
  h_memLp := memLp_top_const 1
  h_nonneg := ae_of_all _ fun _ => zero_le_one
  μ₀_mem := ⟨memH1On_zero _, MemLp.zero'⟩
  σ₀_mem := ⟨memH1On_zero _, MemLp.zero'⟩
  φ₀_neumann := ⟨fun _ => 0, MemLp.zero', MemLp.zero', fun _ _ => 0,
    fun _ => ⟨MemLp.zero', fun _ _ => by simp [exampleSystem]⟩, fun _ _ _ => by simp⟩
  φ₀_separated := ⟨-1 / 2, 1 / 2, by norm_num, by norm_num,
    ae_of_all _ fun _ => by norm_num [exampleSystem]⟩
  bounds := fun _ => by norm_num [exampleSystem]

/-- The logarithmic potential has derivative `0` at `0`. -/
theorem deriv_logPotential_zero : deriv logPotential 0 = 0 := by
  rw [(hasDerivAt_logPotential (by norm_num)).deriv]
  simp

/-- Non-vacuity of the strong-solution predicate for a nonzero control: for the example system
with `P = p`, the zero state is a strong solution for the constant control `u = (p, p)`. -/
theorem const_isStrongSolution (p : ℝ) :
    IsStrongSolution (exampleSystem p) (fun _ _ _ => p) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    isParabolicTrajectory_zero _ _, isPhaseTrajectory_zero _ _,
    isParabolicTrajectory_zero _ _, MemLp.zero', MemLp.zero',
    fun _ _ _ _ => by norm_num, EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl,
    ae_of_all _ fun _ => ?_⟩
  simp only [exampleSystem, deriv_logPotential_zero, deriv_const']
  refine ⟨by ring, by ring, by ring⟩

/-- The example cost data: `b₁ = b₂ = b₃ = κ = 1` and zero targets. -/
noncomputable def exampleCost : CostData where
  b₁ := 1
  b₂ := 1
  b₃ := 1
  κ := 1
  φQ := fun _ _ => 0
  φΩ := fun _ => 0

/-- Non-vacuity of (C1)–(C2) for the example cost data. -/
theorem exampleCost_assumptions (p : ℝ) : exampleCost.Assumptions (exampleSystem p) where
  b₁_nonneg := zero_le_one
  b₂_nonneg := zero_le_one
  b₃_pos := one_pos
  κ_pos := one_pos
  φQ_memLp := MemLp.zero'
  φΩ_memH1 := memH1On_zero _

/-- The zero control is admissible for the example system. -/
theorem zero_isAdmissible (p : ℝ) : IsAdmissible (exampleSystem p) (fun _ _ _ => 0) :=
  fun _ => ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by norm_num [exampleSystem]⟩

/-- The zero adjoint state is a weak adjoint solution for the zero state and the zero targets of
the example cost data. -/
theorem zero_isAdjointSolution (p : ℝ) :
    IsAdjointSolution (exampleSystem p) exampleCost (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0,
    isParabolicTrajectory_zero _ _, isParabolicTrajectory_zero _ _, MemLp.zero', MemLp.zero',
    MemLp.zero', fun _ => MemLp.zero', ae_of_all _ fun _ _ _ _ => by simp,
    ⟨0, ae_of_all _ fun _ => by simp⟩, ae_of_all _ fun _ => by simp,
    ae_of_all _ fun _ => by simp, ae_of_all _ fun _ => by simp, fun ψ _ _ _ => ?_⟩
  simp [exampleCost]

/-- The cost of the example vanishes at the zero control and zero tumour fraction. -/
theorem cost_zero (p : ℝ) :
    cost (exampleSystem p) exampleCost (fun _ _ _ => 0) (fun _ _ => 0) = 0 := by
  simp [cost, smoothCost, l1Cost, exampleCost]

/-- The cost of the example is nonnegative. -/
theorem cost_nonneg (p : ℝ) (w : Control) (φ : ℝ → E 3 → ℝ) :
    0 ≤ cost (exampleSystem p) exampleCost w φ := by
  have h1 : 0 ≤ ∫ z, (φ z.1 z.2 - exampleCost.φQ z.1 z.2) ^ 2
      ∂(spaceTimeMeasure (exampleSystem p).Ω (exampleSystem p).T) :=
    integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ x in (exampleSystem p).Ω, (φ (exampleSystem p).T x - exampleCost.φΩ x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have h3 : 0 ≤ ∫ z, ∑ i, w i z.1 z.2 ^ 2
      ∂(spaceTimeMeasure (exampleSystem p).Ω (exampleSystem p).T) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ l1Cost (exampleSystem p) w :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [cost, smoothCost]
  simp only [exampleCost] at h1 h2 h4 ⊢
  linarith

/-- The zero control is locally optimal for the example (its cost is `0` and every cost is
nonnegative). -/
theorem zero_isLocalMinimizer (p : ℝ) :
    IsLocalMinimizer (exampleSystem p) exampleCost (fun _ _ _ => 0) (fun _ _ => 0) :=
  ⟨1, one_pos, fun w _ _ _ φ' _ _ => by
    rw [cost_zero]
    exact cost_nonneg p w φ'⟩

/-- The zero control, with zero adjoint components and zero multiplier, satisfies the
first-order system of the example. -/
theorem zero_satisfiesFirstOrder (p : ℝ) :
    SatisfiesFirstOrder (exampleSystem p) exampleCost (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨fun _ => ⟨MemLp.zero', ae_of_all _ fun _ => by simp⟩, fun w _ => ?_⟩
  simp [exampleSystem, exampleCost]

/-- For the example, every critical direction at the zero control that admits a linearized
solution is zero almost everywhere, so the coercivity condition holds. -/
theorem zero_coercive (p : ℝ) : ∀ v : Control,
    IsCriticalDirection (exampleSystem p) exampleCost (fun _ _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) v →
    ¬ (∀ i, Function.uncurry (v i) =ᵐ[spaceTimeMeasure (exampleSystem p).Ω
      (exampleSystem p).T] 0) →
    ∀ η ξ θ, IsLinearizedSolution (exampleSystem p) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) v η ξ θ →
      0 < secondVariation (exampleSystem p) exampleCost (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) v η ξ θ := by
  intro v hv hne η ξ θ hlin
  exfalso
  apply hne
  set ν := spaceTimeMeasure (exampleSystem p).Ω (exampleSystem p).T
  have hcrit := hv.2 η ξ θ hlin
  have hfv : firstVariation (exampleSystem p) exampleCost (fun _ _ _ => 0) (fun _ _ => 0) v ξ =
      0 := by
    simp [firstVariation, exampleCost]
  rw [hfv, zero_add] at hcrit
  have hl1 : ∫ z, ∑ i, |v i z.1 z.2| ∂ν = 0 := by
    simpa [exampleCost, l1DirDeriv, absDirDeriv] using hcrit
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_spaceTimeMeasure Metric.isBounded_ball _
  have hint : ∀ i, Integrable (Function.uncurry (v i)) ν :=
    fun i => (hv.1 i).1.integrable one_le_two
  have hsumint : Integrable (fun z : ℝ × E 3 => ∑ i, |v i z.1 z.2|) ν := by
    simp only [Fin.sum_univ_two]
    exact (hint 0).abs.fun_add (hint 1).abs
  have hsum := (integral_eq_zero_iff_of_nonneg
    (fun z => Finset.sum_nonneg fun i _ => abs_nonneg (v i z.1 z.2)) hsumint).1 hl1
  have hz2 : ∀ᵐ z ∂ν, v 0 z.1 z.2 = 0 ∧ v 1 z.1 z.2 = 0 := by
    filter_upwards [hsum] with z hz
    simp only [Fin.sum_univ_two, Pi.zero_apply] at hz
    have h0 := abs_nonneg (v 0 z.1 z.2)
    have h1 := abs_nonneg (v 1 z.1 z.2)
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  rw [Fin.forall_fin_two]
  exact ⟨hz2.mono fun z hz => by simpa [Function.uncurry_def] using hz.1,
    hz2.mono fun z hz => by simpa [Function.uncurry_def] using hz.2⟩

/-- Non-vacuity of the joint hypotheses of the second-order sufficient condition
(`quadraticGrowth_of_secondOrder`) and of the optimality theorems: for the example system with
`P = 0` and the example cost data, the zero control with zero state, zero adjoint state and zero
multiplier satisfies (A1)–(A5), `uLow < 0 < uHigh`, (C1)–(C2), admissibility, the state and
adjoint equations, local optimality, the first-order system and the coercivity condition. -/
theorem secondOrder_hypotheses_satisfiable :
    (exampleSystem 0).Assumptions ∧ (∀ i, (exampleSystem 0).uLow i < 0) ∧
      (∀ i, 0 < (exampleSystem 0).uHigh i) ∧ exampleCost.Assumptions (exampleSystem 0) ∧
      IsAdmissible (exampleSystem 0) (fun _ _ _ => 0) ∧
      IsStrongSolution (exampleSystem 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) ∧
      IsAdjointSolution (exampleSystem 0) exampleCost (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
      IsLocalMinimizer (exampleSystem 0) exampleCost (fun _ _ _ => 0) (fun _ _ => 0) ∧
      SatisfiesFirstOrder (exampleSystem 0) exampleCost (fun _ _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ _ => 0) ∧
      ∀ v : Control,
        IsCriticalDirection (exampleSystem 0) exampleCost (fun _ _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) (fun _ _ => 0) v →
        ¬ (∀ i, Function.uncurry (v i) =ᵐ[spaceTimeMeasure (exampleSystem 0).Ω
          (exampleSystem 0).T] 0) →
        ∀ η ξ θ, IsLinearizedSolution (exampleSystem 0) (fun _ _ => 0) (fun _ _ => 0)
          (fun _ _ => 0) v η ξ θ →
          0 < secondVariation (exampleSystem 0) exampleCost (fun _ _ => 0) (fun _ _ => 0)
            (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) v η ξ θ :=
  ⟨exampleSystem_assumptions le_rfl, fun _ => by norm_num [exampleSystem],
    fun _ => by norm_num [exampleSystem], exampleCost_assumptions 0, zero_isAdmissible 0,
    by simpa using const_isStrongSolution 0, zero_isAdjointSolution 0, zero_isLocalMinimizer 0,
    zero_satisfiesFirstOrder 0, zero_coercive 0⟩

/-- The pointwise directional derivative of `|·|` on each branch. -/
example : absDirDeriv 2 3 = 3 ∧ absDirDeriv (-2) 3 = -3 ∧ absDirDeriv 0 (-3) = 3 := by
  norm_num [absDirDeriv]

/-- A Neumann Laplacian needs an `L²(Ω)` right-hand side: a pair whose second function is not in
`L²(Ω)` is rejected. -/
example (Ω : Set (E 3)) (v w : E 3 → ℝ) (hw : ¬ MemLp w 2 (volume.restrict Ω)) :
    ¬ IsNeumannLaplacian Ω v w :=
  fun h => hw h.2.1

/-- A weak time derivative needs an `L²(Q)` witness: a witness not in `L²(Q)` is rejected. -/
example (Ω : Set (E 3)) (T : ℝ) (y yt : ℝ → E 3 → ℝ)
    (h : ¬ MemLp (Function.uncurry yt) 2 (spaceTimeMeasure Ω T)) : ¬ IsWeakTimeDeriv Ω T y yt :=
  fun hy => h hy.2.1

end DomainsTest.Biology.CancerGenomics.SparsePhaseFieldControl
