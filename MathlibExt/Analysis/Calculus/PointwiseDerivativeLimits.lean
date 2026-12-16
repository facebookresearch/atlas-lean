/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Pointwise derivative convergence without a differentiable limit

The rational peaks narrow at the origin. At fixed points their derivatives tend to zero, but
sampling the derivatives at moving points detects the failure of uniform convergence.
-/

@[expose] public section

open Set Filter Topology

namespace Real

/-- **Rational peaks on the real line.** For a nonnegative integer $n$ and a real number $x$,
let $F_n(x)=1/(1+(n+1)x^2)$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.2,
Example 6.2.9, p. 239, with the first function indexed by zero. -/
noncomputable def rationalPeak (n : ℕ) (x : ℝ) : ℝ := (1 + (n + 1 : ℝ) * x ^ 2)⁻¹

/-- **Derivative of a rational peak.** For every nonnegative integer $n$ the function
$F_n(x)=1/(1+(n+1)x^2)$ has derivative $-2(n+1)x/(1+(n+1)x^2)^2$ at every real $x$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.2,
Example 6.2.9, p. 239, with the first function indexed by zero. -/
theorem hasDerivAt_rationalPeak (n : ℕ) (x : ℝ) : HasDerivAt (rationalPeak n)
    (-2 * (n + 1 : ℝ) * x / (1 + (n + 1 : ℝ) * x^2)^2) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (n + 1 : ℝ)).const_add 1).fun_inv (by positivity)
  apply h.congr_deriv
  push_cast
  ring

private noncomputable def scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem scale_pos (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity

private theorem scale_lim : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem peak_limit (x : ℝ) : Tendsto (fun n => rationalPeak n x) atTop
    (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases hx : x = 0
  · subst x; simp [rationalPeak]
  · simp only [ite_eq_right hx]
    have hden := scale_lim.add_const (x^2)
    have hq := scale_lim.div hden (by simp [hx])
    rw [zero_div] at hq
    apply hq.congr
    intro n
    change scale n / (scale n + x^2) = (1 + (n + 1 : ℝ)*x^2)⁻¹
    dsimp [scale]; field_simp

private theorem peak_deriv_limit (x : ℝ) : Tendsto (fun n => deriv (rationalPeak n) x) atTop
    (𝓝 0) := by
  by_cases hx : x = 0
  · subst x; simp only [(hasDerivAt_rationalPeak _ _).deriv, mul_zero, zero_div]
    exact tendsto_const_nhds
  · have hq := (scale_lim.const_mul (-2*x)).div ((scale_lim.add_const (x^2)).pow 2) (by simp [hx])
    rw [mul_zero, zero_div] at hq
    apply hq.congr
    intro n
    rw [(hasDerivAt_rationalPeak _ _).deriv]
    change (-2*x*scale n) / (scale n + x^2)^2 = _
    dsimp [scale]; field_simp

private theorem not_uniform_peak_deriv {S : Set ℝ} (hs : OrdConnected S) (hz : 0 ∈ S)
    {x : ℝ} (hx : x ∈ S) (hne : x ≠ 0) :
    ¬ TendstoUniformlyOn (fun n => deriv (rationalPeak n)) (fun _ => 0) atTop S := by
  intro hu
  let u (n : ℕ) := x * scale n
  have ht : Tendsto u atTop (𝓝 0) := by simpa [u] using scale_lim.const_mul x
  have hmem (n : ℕ) : u n ∈ S := by
    apply hs.uIcc_subset hz hx
    have hs1 : scale n ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    rcases le_total 0 x with h | h
    · exact mem_uIcc.mpr (Or.inl ⟨mul_nonneg h (scale_pos n).le, mul_le_of_le_one_right h hs1⟩)
    · apply mem_uIcc.mpr (Or.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg h (scale_pos n).le⟩)
      exact le_mul_of_le_one_right h hs1
  have hzero := hu.tendsto_comp continuousWithinAt_const
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hmem⟩)
  have hd := ((scale_lim.const_mul (x^2)).const_add 1).pow 2
  have hq := (tendsto_const_nhds (x := -2*x)).div hd (by simp)
  have he : Tendsto (fun n => deriv (rationalPeak n) (u n)) atTop (𝓝 (-2*x)) := by
    apply (show Tendsto (fun n => (-2*x) / (1+x^2*scale n)^2) atTop (𝓝 (-2*x)) by
      change Tendsto (fun n => (-2*x) / (1+x^2*scale n)^2) atTop (𝓝 ((-2*x) / (1+x^2*0)^2)) at hq
      simpa only [mul_zero, add_zero, one_pow, div_one] using hq).congr
    intro n
    rw [(hasDerivAt_rationalPeak _ _).deriv]
    dsimp [u, scale]; field_simp
  have := tendsto_nhds_unique he hzero
  exact hne (by linarith)

/-- **Pointwise convergence of derivatives can accompany a discontinuous function limit.**
Let $F_n(x)=1/(1+(n+1)x^2)$ for real $x$ and $n\ge 0$. These functions converge pointwise to
$1$ at zero and $0$ elsewhere, a limit discontinuous at zero. Their derivatives converge
pointwise to zero, but not uniformly on any real interval containing zero and at least one
nonzero point.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.2,
Example 6.2.9, p. 239 (index shifted by one). Lebl leaves the nonuniformity claim for the reader
to check; the moving-point proof, including when zero is an endpoint, is derived here. -/
theorem rationalPeak_pointwise_counterexample :
    (∀ x : ℝ, Tendsto (fun n => rationalPeak n x) atTop (𝓝 (if x = 0 then 1 else 0))) ∧
    (¬ ContinuousAt (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 0) ∧
    (∀ x : ℝ, Tendsto (fun n => deriv (rationalPeak n) x) atTop (𝓝 0)) ∧
    (∀ S : Set ℝ, OrdConnected S → 0 ∈ S → (∃ x ∈ S, x ≠ 0) →
      ¬ TendstoUniformlyOn (fun n => deriv (rationalPeak n)) (fun _ => 0) atTop S) := by
  refine ⟨peak_limit, ?_, peak_deriv_limit, fun _ hs hz ⟨_, hx, hn⟩ =>
    not_uniform_peak_deriv hs hz hx hn⟩
  intro h
  have hlim := h.tendsto.comp scale_lim
  have he : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := by
    simp [Function.comp_def, (scale_pos _).ne'] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds he)

end Real
