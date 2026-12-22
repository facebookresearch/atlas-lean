/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DelayedStemCellCrossing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Histories, stability and periodic solutions for the two-population system

The phase-space norm is the supremum norm on a delay history, expressed here
by a pointwise bound throughout the compact history interval. Bifurcation
means nonconstant periodic solutions approaching the equilibrium and its
linearized period, not a claim about the stability of those cycles.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Sections 2, 4 and 5.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.DelayedStemCells

/-- Positive equilibrium branch, fixed uniquely by the two balances whenever
it exists. The functions do not claim any particular values off the interval.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Proposition 2.1, Eq. (9). -/
def IsEquilibriumBranch (q : Recruitment) (d : ℝ) (s N : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 (maxDelay d (q.beta 0)), 0 < s t ∧
    Equilibrium q d t (s t, N t)

/-- Lyapunov stability relative to nonnegative histories. The bound covers
all future times; together with the initial-history bound this also controls
every subsequent history segment.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Propositions 4.1–4.2. -/
def Stable (q : Recruitment) (d delay : ℝ) (e : ℝ × ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, Solves q d delay u →
    (∀ s ∈ Icc (-delay) 0, dist (u s) e < η) → ∀ t ≥ 0, dist (u t) e < ε

/-- Local asymptotic stability adds attraction of all sufficiently close
nonnegative histories to Lyapunov stability.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Theorem 5.1. -/
def LocallyAsymptoticallyStable (q : Recruitment) (d delay : ℝ) (e : ℝ × ℝ) : Prop :=
  Stable q d delay e ∧ ∃ η > (0 : ℝ), ∀ u, Solves q d delay u →
    (∀ s ∈ Icc (-delay) 0, dist (u s) e < η) → Tendsto u atTop (𝓝 e)

/-- Classical nonnegative periodic solutions satisfy the delay equation on
all real times, are genuinely nonconstant, and have the specified period.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Theorem 5.1. -/
def IsPeriodicSolution (q : Recruitment) (d delay period : ℝ) (u : ℝ → ℝ × ℝ) : Prop :=
  0 < period ∧ Function.Periodic u period ∧ (∃ s t, u s ≠ u t) ∧
    ∀ t, 0 ≤ (u t).1 ∧ 0 ≤ (u t).2 ∧
      HasDerivAt u (drift q d delay (u t) (u (t - delay))) t

/-- Existence of nonconstant periodic solutions arbitrarily close to the
positive equilibrium at the critical delay, with period approaching the
linearized period. No direction or orbital-stability claim is made.

Derived here as the local existence conclusion of the Hopf theorem.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Theorem 5.1(ii). -/
def HasHopfCycles (q : Recruitment) (d critical w : ℝ) (e : ℝ × ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ delay ∈ Ico 0 (maxDelay d (q.beta 0)), ∃ period u,
    |delay - critical| < η ∧ |period - 2 * Real.pi / w| < η ∧
      IsPeriodicSolution q d delay period u ∧ ∀ t, dist (u t) e < η

/-- The extinction Lyapunov functional is the resting population plus the
recruitment accumulated during the most recent delay, with two survivors per
recruitment flux multiplied by the cycle survival probability.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, proof of Proposition 4.2. -/
noncomputable def extinctionFunctional (d delay : ℝ) (rest flux : ℝ → ℝ) (t : ℝ) : ℝ :=
  rest t + 2 * survival d delay * ∫ s in (t - delay)..t, flux s

/-- The delayed flux cancels exactly from the Lyapunov derivative once the
resting equation is imposed. The flux is treated as a continuous function
of time, independently of its origin in the two compartments.

Derived here by differentiating both ends of the moving interval.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, Eq. (19). -/
theorem extinctionFunctional_derivative {d delay t : ℝ} {rest flux : ℝ → ℝ}
    (hf : Continuous flux)
    (hr : HasDerivAt rest (-d * rest t - flux t + 2 * survival d delay * flux (t - delay)) t) :
    HasDerivAt (extinctionFunctional d delay rest flux)
      (-d * rest t + gain d delay * flux t) t := by
  have hp (x : ℝ) : HasDerivAt (fun b => ∫ s in (0 : ℝ)..b, flux s) (flux x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ht := (hasDerivAt_id' t).sub_const delay
  have hshift := (hp (t - delay)).comp t ht
  have hInt := (hp t).fun_sub hshift
  have h := hr.fun_add (hInt.const_mul (2 * survival d delay))
  convert h using 1
  · funext x
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (x - delay))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (x - delay) x)
    unfold extinctionFunctional
    simp only [Function.comp_apply]
    rw [← hi]
    ring
  · unfold gain
    simp only [mul_one]
    ring

/-- At or below the extinction threshold the Lyapunov derivative is
nonpositive on nonnegative states. Negative net gain is handled separately;
multiplying a decreasing-rate comparison by a negative gain would reverse it.

Derived here from the sign of gain and the recruitment bound at zero total population.

Source: Crauste, <https://arxiv.org/abs/0904.2495v1>, proof of Proposition 4.2, Eq. (19). -/
theorem extinction_derivative_nonpos (q : Recruitment) (d delay s N : ℝ)
    (hd : 0 < d) (hs : 0 ≤ s) (hN : 0 ≤ N) (h : gain d delay * q.beta 0 ≤ d) :
    -d * N + gain d delay * (q.beta s * N) ≤ 0 := by
  have hg : gain d delay * q.beta s ≤ d := by
    rcases le_or_gt (gain d delay) 0 with hg | hg
    · exact (mul_nonpos_of_nonpos_of_nonneg hg (q.positive s hs).le).trans hd.le
    · exact (mul_le_mul_of_nonneg_left (q.decreasing.antitoneOn le_rfl hs hs) hg.le).trans h
  have hprod := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg) hN
  linarith only [hprod]

end Domains.Biology.Dynamics.DelayedStemCells
