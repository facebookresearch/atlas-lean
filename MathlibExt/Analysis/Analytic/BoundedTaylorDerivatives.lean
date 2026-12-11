/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Real Taylor series with bounded derivatives at the center

The factorial in a Taylor coefficient turns a geometric derivative bound into an
exponential-series majorant at every real argument. Only the Taylor series is global;
its sum need only agree locally with the function that specified the derivatives.
-/

public section

open Filter Topology Set FormalMultilinearSeries
open scoped NNReal ENNReal

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : FormalMultilinearSeries ℝ ℝ E} {f : ℝ → E} {a M A : ℝ}

private lemma coeff_norm_le_div_factorial (h : HasFPowerSeriesAt f p a)
    (hb : ∀ n, ‖iteratedDeriv n f a‖ ≤ M * A ^ n) (n : ℕ) :
    ‖p n‖ ≤ M * A ^ n / n.factorial := by
  obtain ⟨r, hr⟩ := h
  have hid : n.factorial • p.coeff n = iteratedDeriv n f a := by
    simpa only [iteratedDeriv_eq_iteratedFDeriv, apply_eq_pow_smul_coeff, one_pow, one_smul] using
      hr.factorial_smul (1 : ℝ) n
  have hn := hb n
  rw [← hid, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hn
  rw [norm_apply_eq_norm_coef, le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial), mul_comm]
  exact hn

/-- **Infinite Taylor radius from a geometric derivative bound.**
Suppose a power series $p$ represents a function $f$ from the real line to a real Banach
space on a neighborhood of $a$. If there are real constants $M,A$ with
$\lVert f^{(n)}(a)\rVert\le M A^n$ for all integers $n\ge0$, then $p$ has infinite
radius of convergence. The zeroth derivative means $f$ itself.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, Exercise 11.3.6, p. 162, and (11.1),
p. 156, https://www.jirka.org/ra/. The exercise uses a uniform bound at the origin. The
geometric bound, arbitrary real center and Banach-valued statement are derived here. -/
theorem radius_eq_top_of_geometric_derivative_bound (h : HasFPowerSeriesAt f p a)
    (hb : ∀ n, ‖iteratedDeriv n f a‖ ≤ M * A ^ n) : p.radius = ⊤ := by
  apply p.radius_eq_top_of_summable_norm
  intro r
  apply ((Real.summable_pow_div_factorial (A * r)).mul_left M).of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
  intro n
  calc ‖p n‖ * (r : ℝ) ^ n ≤ (M * A ^ n / n.factorial) * r ^ n := by
         gcongr; exact coeff_norm_le_div_factorial h hb n
       _ = _ := by rw [mul_pow]; ring

/-- **Absolute convergence of the Taylor series with bounded derivatives at its center.**
Let $p$ be a local power series with coefficients $c_n$ for a function $f$ from the real
line to a real Banach space at $a$. If $\lVert f^{(n)}(a)\rVert\le M$ for every
$n\ge0$, then $p$ has infinite radius, and for every real increment $t$ the series
$\sum_{n\ge0}\lVert t^n c_n\rVert$ converges.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, Exercise 11.3.6, p. 162,
https://www.jirka.org/ra/. This gives the real-variable convergence conclusion; the Banach
target, arbitrary center and explicit absolute-summability formulation are derived here. -/
theorem taylor_absolutely_summable_of_bounded_derivatives (h : HasFPowerSeriesAt f p a)
    (hb : ∀ n, ‖iteratedDeriv n f a‖ ≤ M) :
    p.radius = ⊤ ∧ ∀ t : ℝ, Summable (fun n ↦ ‖t ^ n • p.coeff n‖) := by
  have hr := radius_eq_top_of_geometric_derivative_bound (A := 1) h (by simpa using hb)
  refine ⟨hr, fun t ↦ ?_⟩
  have ht : t ∈ Metric.eball (0 : ℝ) p.radius := by simp [hr]
  simpa only [apply_eq_pow_smul_coeff] using p.summable_norm_apply ht

/-- **Global Taylor sum agreeing with its original real germ.**
Let a power series $p$ represent $f:\mathbb R\to E$ near a real center $a$, where $E$ is
a real Banach space. Suppose $\lVert f^{(n)}(a)\rVert\le M A^n$ for all integers $n\ge0$.
There is a function $g:\mathbb R\to E$ represented by $p$ about $a$ on the whole real
line, and $f=g$ on a neighborhood of $a$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.3, Exercise 11.3.6, p. 162,
https://www.jirka.org/ra/. The exercise asks for convergence of the series, not equality
with $f$ everywhere. The global real Taylor sum with local agreement is derived here. -/
theorem exists_global_taylor_sum_of_geometric_derivative_bound (h : HasFPowerSeriesAt f p a)
    (hb : ∀ n, ‖iteratedDeriv n f a‖ ≤ M * A ^ n) :
    ∃ g : ℝ → E, HasFPowerSeriesOnBall g p a ⊤ ∧ f =ᶠ[𝓝 a] g := by
  obtain ⟨r, hloc⟩ := h
  have htop := radius_eq_top_of_geometric_derivative_bound hloc.hasFPowerSeriesAt hb
  let g (x : ℝ) := p.sum (x - a)
  have hg : HasFPowerSeriesOnBall g p a ⊤ := by
    have hfull := (p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [htop])).comp_sub a
    simpa [g, htop] using hfull
  exact ⟨g, hg, Filter.mem_of_superset (Metric.eball_mem_nhds a hloc.r_pos)
    (hloc.unique (hg.mono hloc.r_pos le_top))⟩

end Real
