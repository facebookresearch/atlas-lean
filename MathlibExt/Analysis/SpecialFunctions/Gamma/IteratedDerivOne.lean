/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDeriv
public import MathlibExt.Analysis.SpecialFunctions.Gamma.PolygammaOne
public import MathlibExt.NumberTheory.LSeries.ZetaThreeBounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The derivatives of the Gamma function at `1` up to order four

With `γ` the Euler–Mascheroni constant and `ζ` the Riemann zeta function,
`Γ''(1) = γ² + ζ(2)`, `Γ'''(1) = -γ³ - 3γζ(2) - 2ζ(3)` and
`Γ''''(1) = γ⁴ + 6γ²ζ(2) + 8γζ(3) + 3ζ(2)² + 6ζ(4)` (Mathlib has `Γ'(1) = -γ`); equivalently, the
moments `∫_0^∞ (log t)^k e^{-t} dt` for `k = 2, 3, 4` are `γ² + π²/6`, `-γ³ - γπ²/2 - 2ζ(3)` and
`γ⁴ + γ²π² + 8γζ(3) + 3π⁴/20`.

## Proof

On `Re s > 0`, `Γ' = Γψ` with `ψ` the digamma function, so `Γ^{(k)} = Γ P_k` with
`P_{k+1} = ψ P_k + P_k'`: `P_1 = ψ`, `P_2 = ψ² + ψ'`, `P_3 = ψ³ + 3ψψ' + ψ''`,
`P_4 = ψ⁴ + 6ψ²ψ' + 4ψψ'' + 3ψ'² + ψ'''`. At `1`, `ψ(1) = -γ` (`Complex.digamma_one`) and
`ψ^{(n)}(1) = (-1)^{n+1} n! ζ(n + 1)` (`Complex.iteratedDeriv_digamma_one`); the moments are
`Γ^{(k)}(1)` by `Complex.iteratedDeriv_Gamma_one`.
-/

@[expose] public section

namespace Complex

open Set Filter MeasureTheory
open scoped Topology

namespace GammaIteratedDerivOne

-- The half-plane `Re s > 0`.
private def U : Set ℂ := {s : ℂ | 0 < s.re}

private theorem isOpen_U : IsOpen U := isOpen_Ioi.preimage continuous_re

private theorem not_nonpos_int {w : ℂ} (hw : w ∈ U) (m : ℕ) : w ≠ -m := by
  intro h
  have h' := congrArg re h
  have hw' : 0 < w.re := hw
  simp at h'
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

-- `ψ^{(n)}` and its derivative on `Re s > 0`.
private noncomputable def ψn (n : ℕ) : ℂ → ℂ := iteratedDeriv n digamma

private theorem hasDerivAt_ψn (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    HasDerivAt (ψn n) (ψn (n + 1) w) w := by
  have han : AnalyticOnNhd ℂ digamma U := fun z hz => analyticAt_digamma z (not_nonpos_int hz)
  have h := ((han.iterated_deriv n) w hw).differentiableAt.hasDerivAt
  rw [← iteratedDeriv_eq_iterate] at h
  simpa only [ψn, iteratedDeriv_succ] using h

-- `Γ' = Γψ` on `Re s > 0`.
private theorem hasDerivAt_Gamma' {w : ℂ} (hw : w ∈ U) :
    HasDerivAt Gamma (Gamma w * ψn 0 w) w := by
  have h := (differentiableAt_Gamma w (not_nonpos_int hw)).hasDerivAt
  convert h using 1
  have hne : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos hw
  simp only [ψn, iteratedDeriv_zero, digamma_def, logDeriv_apply]
  field_simp

-- One step: if `Γ^{(k)} = Γ P` on `Re s > 0`, then `Γ^{(k+1)} = Γ (ψ P + P')` there.
private theorem step {k : ℕ} {P P' : ℂ → ℂ} (hP : ∀ w ∈ U, HasDerivAt P (P' w) w)
    (hk : ∀ w ∈ U, iteratedDeriv k Gamma w = Gamma w * P w) :
    ∀ w ∈ U, iteratedDeriv (k + 1) Gamma w = Gamma w * (ψn 0 w * P w + P' w) := by
  intro w hw
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv k Gamma =ᶠ[𝓝 w] fun v => Gamma v * P v := by
    filter_upwards [isOpen_U.mem_nhds hw] with v hv
    exact hk v hv
  have hd := (hasDerivAt_Gamma' hw).mul (hP w hw)
  rw [hev.deriv_eq, show (fun v => Gamma v * P v) = Gamma * P from rfl, hd.deriv]
  ring

private theorem formulas :
    ∀ w ∈ U,
      iteratedDeriv 2 Gamma w = Gamma w * (ψn 0 w ^ 2 + ψn 1 w) ∧
      iteratedDeriv 3 Gamma w = Gamma w * (ψn 0 w ^ 3 + 3 * ψn 0 w * ψn 1 w + ψn 2 w) ∧
      iteratedDeriv 4 Gamma w = Gamma w * (ψn 0 w ^ 4 + 6 * ψn 0 w ^ 2 * ψn 1 w +
        4 * ψn 0 w * ψn 2 w + 3 * ψn 1 w ^ 2 + ψn 3 w) := by
  have h1 : ∀ w ∈ U, iteratedDeriv 1 Gamma w = Gamma w * ψn 0 w := fun w hw => by
    rw [iteratedDeriv_one]
    exact (hasDerivAt_Gamma' hw).deriv
  have h2 := step (fun w hw => hasDerivAt_ψn 0 hw) h1
  have h2' : ∀ w ∈ U, iteratedDeriv 2 Gamma w = Gamma w * (ψn 0 w ^ 2 + ψn 1 w) :=
    fun w hw => by rw [h2 w hw]; ring
  have h3 := step (P := fun v => ψn 0 v ^ 2 + ψn 1 v)
    (P' := fun v => 2 * ψn 0 v * ψn 1 v + ψn 2 v) (fun w hw => by
      have := ((hasDerivAt_ψn 0 hw).pow 2).add (hasDerivAt_ψn 1 hw)
      convert this using 1
      norm_num) h2'
  have h3' : ∀ w ∈ U, iteratedDeriv 3 Gamma w =
      Gamma w * (ψn 0 w ^ 3 + 3 * ψn 0 w * ψn 1 w + ψn 2 w) :=
    fun w hw => by rw [h3 w hw]; ring
  have h4 := step (P := fun v => ψn 0 v ^ 3 + 3 * ψn 0 v * ψn 1 v + ψn 2 v)
    (P' := fun v => 3 * ψn 0 v ^ 2 * ψn 1 v + 3 * (ψn 1 v * ψn 1 v + ψn 0 v * ψn 2 v) + ψn 3 v)
    (fun w hw => by
      have := (((hasDerivAt_ψn 0 hw).pow 3).add
        (((hasDerivAt_ψn 0 hw).const_mul 3).mul (hasDerivAt_ψn 1 hw))).add (hasDerivAt_ψn 2 hw)
      convert this using 1
      norm_num
      ring) h3'
  intro w hw
  refine ⟨h2' w hw, h3' w hw, ?_⟩
  rw [h4 w hw]
  ring

private theorem one_mem : (1 : ℂ) ∈ U := by change (0 : ℝ) < (1 : ℂ).re; norm_num

private theorem ψn_one :
    ψn 0 1 = -Real.eulerMascheroniConstant ∧ ψn 1 1 = riemannZeta 2 ∧
      ψn 2 1 = -2 * riemannZeta 3 ∧ ψn 3 1 = 6 * riemannZeta 4 := by
  refine ⟨by simp [ψn, digamma_one], ?_, ?_, ?_⟩
  · rw [ψn, iteratedDeriv_digamma_one le_rfl]; norm_num
  · rw [ψn, iteratedDeriv_digamma_one (by norm_num)]; norm_num [Nat.factorial]
  · rw [ψn, iteratedDeriv_digamma_one (by norm_num)]; norm_num [Nat.factorial]

end GammaIteratedDerivOne

open GammaIteratedDerivOne

/-- **The second, third and fourth derivatives of `Γ` at `1`.** With `γ` the Euler–Mascheroni
constant and `ζ` the Riemann zeta function,
$$\Gamma''(1) = \gamma^2 + \zeta(2), \qquad
  \Gamma'''(1) = -\gamma^3 - 3\gamma\zeta(2) - 2\zeta(3),$$
$$\Gamma''''(1) = \gamma^4 + 6\gamma^2\zeta(2) + 8\gamma\zeta(3) + 3\zeta(2)^2 + 6\zeta(4).$$
Mathlib's `Real.eulerMascheroniConstant_eq_neg_deriv` is `Γ'(1) = -γ`. -/
theorem iteratedDeriv_Gamma_one_two_three_four :
    iteratedDeriv 2 Gamma 1 = (Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2 ∧
      iteratedDeriv 3 Gamma 1 = -(Real.eulerMascheroniConstant : ℂ) ^ 3 -
        3 * Real.eulerMascheroniConstant * riemannZeta 2 - 2 * riemannZeta 3 ∧
      iteratedDeriv 4 Gamma 1 = (Real.eulerMascheroniConstant : ℂ) ^ 4 +
        6 * (Real.eulerMascheroniConstant : ℂ) ^ 2 * riemannZeta 2 +
        8 * Real.eulerMascheroniConstant * riemannZeta 3 + 3 * riemannZeta 2 ^ 2 +
        6 * riemannZeta 4 := by
  obtain ⟨h2, h3, h4⟩ := formulas 1 one_mem
  obtain ⟨e0, e1, e2, e3⟩ := ψn_one
  simp only [Gamma_one, e0, e1, e2, e3] at h2 h3 h4
  refine ⟨by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring⟩

/-- **The logarithmic moments of the exponential distribution, up to order four.** With `γ` the
Euler–Mascheroni constant and `ζ` the Riemann zeta function,
$$\int_0^\infty (\log t)^2 e^{-t}\,dt = \gamma^2 + \frac{\pi^2}{6}, \qquad
  \int_0^\infty (\log t)^3 e^{-t}\,dt = -\gamma^3 - \frac{\gamma\pi^2}{2} - 2\zeta(3),$$
$$\int_0^\infty (\log t)^4 e^{-t}\,dt = \gamma^4 + \gamma^2\pi^2 + 8\gamma\zeta(3) +
  \frac{3\pi^4}{20}.$$
Mathlib's `Real.eulerMascheroniConstant_eq_neg_integral_log` is the first moment, `-γ`. -/
theorem integral_log_pow_mul_exp_neg_two_three_four :
    ∫ t in Ioi (0 : ℝ), Real.log t ^ 2 * Real.exp (-t) =
        Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 ∧
      ∫ t in Ioi (0 : ℝ), Real.log t ^ 3 * Real.exp (-t) = -Real.eulerMascheroniConstant ^ 3 -
        Real.eulerMascheroniConstant * Real.pi ^ 2 / 2 - 2 * (riemannZeta 3).re ∧
      ∫ t in Ioi (0 : ℝ), Real.log t ^ 4 * Real.exp (-t) = Real.eulerMascheroniConstant ^ 4 +
        Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 +
        8 * Real.eulerMascheroniConstant * (riemannZeta 3).re + 3 * Real.pi ^ 4 / 20 := by
  obtain ⟨h2, h3, h4⟩ := iteratedDeriv_Gamma_one_two_three_four
  have hz3 : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
    have him := riemannZeta_im_eq_zero_of_one_lt (x := 3) (by norm_num)
    push_cast at him
    exact Complex.ext (by simp) (by simpa using him)
  rw [iteratedDeriv_Gamma_one, riemannZeta_two] at h2
  rw [iteratedDeriv_Gamma_one, riemannZeta_two, hz3] at h3
  rw [iteratedDeriv_Gamma_one, riemannZeta_two, riemannZeta_four, hz3] at h4
  refine ⟨ofReal_injective ?_, ofReal_injective ?_, ofReal_injective ?_⟩
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring
  · rw [h4]; push_cast; ring

end Complex
