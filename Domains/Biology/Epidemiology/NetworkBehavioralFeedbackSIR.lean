/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.LyapunovStability

/-!
# Network behavioral-feedback SIR epidemic model

The rate of new infections in group `i` is `x i * (A x y *ᵥ y) i`, where `x` and `y`
are susceptible and infected fractions and `A x y i j` measures transmission from `j` to `i`.
The recovery rate `γ` is the same in all groups, with units of inverse time.

## Conventions

The groups are indexed by `Fin n`. The equations also make sense for `n = 0`, although the
source uses `n ≥ 1`. Feasible states satisfy `0 ≤ x`, `0 ≤ y` and `x i + y i ≤ 1` in
each group; the recovered fraction is `1 - x i - y i`. The matrix `A` is defined on the full
ambient space, not on a subtype of the cube. `IsSolution` uses two-sided derivatives at `t ≥ 0`,
including at zero. The source assumes `γ > 0` and `A` nonnegative and `C¹` on `[0,1]^{2n}`.
The predicate states only the equations. The results use sign, boundedness, or differentiability
hypotheses where needed.

## Main definitions

* `IsSolution`: the two differential equations, in every group and at each `t ≥ 0`.

## Main results

* `isSolution_const_iff`: the equilibria for positive recovery are the infection-free states.
* `IsSolution.antitoneOn_susceptible`, `IsSolution.antitoneOn_susceptible_add_infected`:
  `x i` and `x i + y i` are non-increasing under their respective sign hypotheses.
* `IsSolution.susceptible_mul_exp_le`, `IsSolution.infected_mul_exp_le`: exponential lower
  bounds, so initially positive fractions stay positive under the stated hypotheses.
* `IsSolution.tendsto_infectionFree`: nonnegative trajectories with nonnegative interaction
  entries and positive recovery converge to an infection-free equilibrium.
* `hasFDerivWithinAt_infected_zero`: the infected block of the linearization at `(x, 0)`.

## Scope

The results concern given trajectories. Existence, uniqueness, and forward invariance of the
feasible state space (Proposition 1(i)) are not addressed. The infected block is computed, but not
the full Jacobian or the stability conclusions of Theorem 1. The monotonicity criterion of
Proposition 2 and the unimodality result of Theorem 2 are outside the scope of this module.

## References

* M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, “Network behavioral-feedback SIR epidemic
  model”, *Automatica* 193 (2026), 113220, <https://doi.org/10.1016/j.automatica.2026.113220>.
  Preprint [arXiv:2507.03852v2](https://arxiv.org/abs/2507.03852v2), §2, equations (2) and (3),
  Proposition 1 and Appendix A; §3, Theorem 1 and Proposition 2; §4, Theorem 2.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace Domains.Biology.Epidemiology.NetworkBehavioralFeedbackSIR

/-- `x` and `y` solve the network behavioral-feedback SIR equations with interaction matrix `A`
and recovery rate `γ`: at each `t ≥ 0` the derivative of each susceptible fraction is minus its
rate of new infections, and the derivative of each infected fraction is that rate minus `γ`
times the infected fraction. Only the differential equations are imposed. -/
structure IsSolution {n : ℕ}
    (A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ) (x y : ℝ → Fin n → ℝ) : Prop where
  /-- The susceptible fraction decreases at the rate of new infections in its group. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → ∀ i,
    HasDerivAt (fun s => x s i) (-(x t i * (A (x t) (y t) *ᵥ y t) i)) t
  /-- The infected fraction gains new infections and loses recoveries at rate `γ * y t i`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → ∀ i,
    HasDerivAt (fun s => y s i) (x t i * (A (x t) (y t) *ᵥ y t) i - γ * y t i) t

variable {n : ℕ} {A : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {γ : ℝ}

/-- For `γ > 0`, a state is an equilibrium (its constant trajectory solves the equations) if
and only if every infected fraction is zero. No sign or regularity assumption on `A` is needed. -/
theorem isSolution_const_iff (hγ : 0 < γ) (x y : Fin n → ℝ) :
    IsSolution A γ (fun _ => x) (fun _ => y) ↔ y = 0 := by
  constructor
  · intro h
    ext i
    have hx := h.hasDerivAt_susceptible 0 le_rfl i
    have hy := h.hasDerivAt_infected 0 le_rfl i
    have hsum := (hx.add hy).congr_deriv (show
      -(x i * (A x y *ᵥ y) i) + (x i * (A x y *ᵥ y) i - γ * y i) = -(γ * y i) by ring)
    have hz := hsum.unique (hasDerivAt_const 0 (x i + y i))
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hγ.ne'
  · rintro rfl
    exact ⟨fun t _ i => by simpa using hasDerivAt_const t (x i),
      fun t _ _ => by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- At zero infection and fixed `x`, the derivative of the infected vector field in `y` within
`[0,1]^n` is the linear map with matrix `diagonal x * A x 0 - γ • 1`. It is enough that each
entry of `A x` is differentiable within the cube at zero. -/
theorem hasFDerivWithinAt_infected_zero (x : Fin n → ℝ)
    (hA : ∀ i j, DifferentiableWithinAt ℝ (fun y => A x y i j) (Icc 0 1) 0) :
    HasFDerivWithinAt (fun y i => x i * (A x y *ᵥ y) i - γ * y i)
      (diagonal x * A x 0 - γ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin.toContinuousLinearMap
      (Icc 0 1) 0 := by
  let B := diagonal x * A x 0 - γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  apply hasFDerivWithinAt_pi''
  intro i
  have hterm (j : Fin n) :
      HasFDerivWithinAt (fun y => A x y i j * y j)
        (A x 0 i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
        (Icc 0 1) 0 := by
    simpa only [Pi.zero_apply, zero_smul, add_zero] using
      (hA i j).hasFDerivWithinAt.fun_mul (hasFDerivWithinAt_apply j _ _)
  have hsum := HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hrec := (hasFDerivWithinAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ) (Icc 0 1)).const_mul γ
  simp only [Matrix.mulVec, dotProduct]
  refine ((hsum.const_mul (x i)).fun_sub hrec).congr_fderiv ?_
  ext v
  change _ = (B *ᵥ v) i
  simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rfl

namespace IsSolution

variable {x y : ℝ → Fin n → ℝ}

private theorem hasDerivAt_total (h : IsSolution A γ x y) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    HasDerivAt (fun s => x s i + y s i) (-(γ * y t i)) t :=
  ((h.hasDerivAt_susceptible t ht i).add (h.hasDerivAt_infected t ht i)).congr_deriv (by ring)

private theorem incidence_nonneg {t : ℝ} (hx : 0 ≤ x t) (hy : 0 ≤ y t)
    (hA : ∀ i j, 0 ≤ A (x t) (y t) i j) (i : Fin n) :
    0 ≤ x t i * (A (x t) (y t) *ᵥ y t) i := by
  rw [Matrix.mulVec, dotProduct]
  exact mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hy j))

/-- The susceptible fraction of every group is non-increasing on `[0, ∞)` if all susceptible
and infected fractions and all entries of `A` along the solution are nonnegative there. -/
theorem antitoneOn_susceptible (h : IsSolution A γ x y)
    (hx : ∀ t ≥ 0, 0 ≤ x t) (hy : ∀ t ≥ 0, 0 ≤ y t)
    (hA : ∀ t ≥ 0, ∀ i j, 0 ≤ A (x t) (y t) i j) (i : Fin n) :
    AntitoneOn (fun t => x t i) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (h.hasDerivAt_susceptible t ht i).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.hasDerivAt_susceptible t (le_of_lt ht) i).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [(h.hasDerivAt_susceptible t ht' i).deriv]
    exact neg_nonpos.mpr (incidence_nonneg (hx t ht') (hy t ht') (hA t ht') i)

/-- The sum of susceptible and infected fractions in each group is non-increasing on `[0, ∞)`
if the recovery rate and the infected fractions are nonnegative there. -/
theorem antitoneOn_susceptible_add_infected (h : IsSolution A γ x y) (hγ : 0 ≤ γ)
    (hy : ∀ t ≥ 0, 0 ≤ y t) (i : Fin n) : AntitoneOn (fun t => x t i + y t i) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht => (h.hasDerivAt_total ht i).continuousAt.continuousWithinAt) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.hasDerivAt_total (le_of_lt ht) i).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [(h.hasDerivAt_total ht' i).deriv]
    exact neg_nonpos.mpr (mul_nonneg hγ (hy t ht' i))

/-- If the susceptible fraction in group `i` is nonnegative on `[0, ∞)` and the interaction
pressure there is bounded above by `K`, then `x T i ≥ x 0 i * exp (-K * T)` for `T ≥ 0`. -/
theorem susceptible_mul_exp_le (h : IsSolution A γ x y) {T K : ℝ} (hT : 0 ≤ T) (i : Fin n)
    (hx : ∀ t ≥ 0, 0 ≤ x t i) (hK : ∀ t ≥ 0, (A (x t) (y t) *ᵥ y t) i ≤ K) :
    x 0 i * Real.exp (-K * T) ≤ x T i := by
  have hbound := le_exp_mul_of_hasDerivWithinAt_Ici (a := K)
    (u := fun t => -x t i) (fun t ht => (h.hasDerivAt_susceptible t ht i).neg.hasDerivWithinAt)
    (fun t ht => by
      simpa only [neg_neg, neg_mul_neg, mul_comm K] using
        mul_le_mul_of_nonneg_left (hK t ht) (hx t ht)) hT
  rw [mul_neg, mul_comm (Real.exp (-K * T))] at hbound
  exact neg_le_neg_iff.mp hbound

/-- In a solution with nonnegative susceptible and infected fractions and interaction entries
on `[0, ∞)`, the infected fraction in group `i` is bounded below by `y 0 i * exp (-γ * t)`. -/
theorem infected_mul_exp_le (h : IsSolution A γ x y)
    (hx : ∀ t ≥ 0, 0 ≤ x t) (hy : ∀ t ≥ 0, 0 ≤ y t)
    (hA : ∀ t ≥ 0, ∀ i j, 0 ≤ A (x t) (y t) i j) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    y 0 i * Real.exp (-γ * t) ≤ y t i := by
  have hbound := le_exp_mul_of_hasDerivWithinAt_Ici (a := γ)
    (u := fun s => -y s i) (fun s hs => (h.hasDerivAt_infected s hs i).neg.hasDerivWithinAt)
    (fun s hs => by linarith [incidence_nonneg (hx s hs) (hy s hs) (hA s hs) i]) ht
  rw [mul_neg, mul_comm (Real.exp (-γ * t))] at hbound
  exact neg_le_neg_iff.mp hbound

/-- For `γ > 0`, if all susceptible and infected fractions and all interaction entries along
a solution are nonnegative on `[0, ∞)`, then it converges to `(s, 0)` with `0 ≤ s ≤ x 0`. -/
theorem tendsto_infectionFree (h : IsSolution A γ x y) (hγ : 0 < γ)
    (hx : ∀ t ≥ 0, 0 ≤ x t) (hy : ∀ t ≥ 0, 0 ≤ y t)
    (hA : ∀ t ≥ 0, ∀ i j, 0 ≤ A (x t) (y t) i j) :
    ∃ s : Fin n → ℝ,
      0 ≤ s ∧ s ≤ x 0 ∧ Tendsto x atTop (𝓝 s) ∧ Tendsto y atTop (𝓝 0) := by
  have hlim {f : ℝ → ℝ} (ha : AntitoneOn f (Ici 0)) (hn : ∀ t ≥ 0, 0 ≤ f t) :
      ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
    let g (t : ℝ) := f (max t 0)
    have hg : Antitone g := fun a b hab =>
      ha (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hb : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hn _ (le_max_right t 0)⟩
    exact ⟨_, (tendsto_atTop_ciInf hg hb).congr'
      (eventually_atTop.2 ⟨0, fun t ht => by simp only [g, max_eq_left ht]⟩)⟩
  have hgroup (i : Fin n) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ x 0 i ∧
      Tendsto (fun t => x t i) atTop (𝓝 s) ∧ Tendsto (fun t => y t i) atTop (𝓝 0) := by
    let total (t : ℝ) := x t i + y t i
    have htotal : ∀ t ≥ 0, 0 ≤ total t := fun t ht => add_nonneg (hx t ht i) (hy t ht i)
    have hxa := h.antitoneOn_susceptible hx hy hA i
    obtain ⟨s, hs⟩ := hlim hxa (fun t ht => hx t ht i)
    obtain ⟨u, hu⟩ := hlim (h.antitoneOn_susceptible_add_infected hγ.le hy i) htotal
    have hyu : Tendsto (fun t => y t i) atTop (𝓝 (u - s)) := by
      simpa [total] using hu.sub hs
    have hyu0 : 0 ≤ u - s := ge_of_tendsto hyu
      (eventually_atTop.2 ⟨0, fun t ht => hy t ht i⟩)
    have heq : u - s = 0 := by
      by_contra hne
      let ε := (u - s) / 2
      have hε : 0 < ε := half_pos (lt_of_le_of_ne hyu0 (Ne.symm hne))
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hyu.eventually_const_lt
        (half_lt_self (lt_of_le_of_ne hyu0 (Ne.symm hne))))
      let T := max a 0
      let d := γ * ε
      have hd : 0 < d := mul_pos hγ hε
      have hT0 : 0 ≤ T := le_max_right a 0
      have hw (t : ℝ) (ht : T ≤ t) :
          HasDerivAt (fun t => total t + d * (t - T)) (-(γ * y t i) + d) t := by
        convert (h.hasDerivAt_total (hT0.trans ht) i).add
          (((hasDerivAt_id t).sub_const T).const_mul d) using 1
        · funext v
          rw [Pi.add_apply]
          rfl
        · rw [mul_one]
      have hanti : AntitoneOn (fun t => total t + d * (t - T)) (Ici T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici T)
          (fun t ht => (hw t ht).continuousAt.continuousWithinAt) ?_ ?_
        · intro t ht
          rw [interior_Ici] at ht
          exact (hw t (le_of_lt ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hw t (le_of_lt ht)).deriv]
          have hle : ε ≤ y t i := (ha t ((le_max_left a 0).trans (le_of_lt ht))).le
          linarith [mul_le_mul_of_nonneg_left hle hγ.le]
      let t := T + (total T + 1) / d
      have hTt : T ≤ t := le_add_of_nonneg_right (div_nonneg (by linarith [htotal T hT0]) hd.le)
      have hle := hanti (self_mem_Ici (a := T)) hTt hTt
      have hprod : d * (t - T) = total T + 1 := by
        simp only [t, add_sub_cancel_left]
        field_simp
      change total t + d * (t - T) ≤ total T + d * (T - T) at hle
      rw [hprod, sub_self, mul_zero, add_zero] at hle
      linarith [htotal t (hT0.trans hTt)]
    refine ⟨s, ge_of_tendsto hs (eventually_atTop.2 ⟨0, fun t ht => hx t ht i⟩), ?_, hs,
      heq ▸ hyu⟩
    exact le_of_tendsto hs (eventually_atTop.2 ⟨0, fun _ ht => hxa self_mem_Ici ht ht⟩)
  choose s hs0 hs_le hs hy0 using hgroup
  exact ⟨s, hs0, hs_le, tendsto_pi_nhds.2 hs, tendsto_pi_nhds.2 hy0⟩

end IsSolution

end Domains.Biology.Epidemiology.NetworkBehavioralFeedbackSIR
