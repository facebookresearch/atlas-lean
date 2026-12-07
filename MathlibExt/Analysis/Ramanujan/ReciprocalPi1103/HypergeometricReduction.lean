/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.HypergeometricCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hypergeometric reduction of the 1103 series

Write `F(z) = ₃F₂(1/2, 1/4, 3/4; 1, 1; z) = ∑ cₙ zⁿ` with `cₙ = (1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³`.
On `(0, 1)` the series can be differentiated termwise, and the operator `a + b z d/dz`
multiplies `cₙ` by `a + b n`. At `z = 1/99⁴` this writes the scaled 1103 series as
`(2206 √2/9801) F(z) + (52780 √2/9801) z F'(z)` (`hasSum_ramanujan1103_differential`).
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103

open MathlibExt.Analysis.Ramanujan MetaMathlibExt.GeneralizedHypergeometric
open scoped Topology

private theorem coeff_abs_le (n : ℕ) : |ramanujanCoeff n| ≤ 1 := by
  rw [abs_of_nonneg (ramanujanCoeff_nonneg n)]
  exact ramanujanCoeff_le_one n

private theorem coeff_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => ramanujanCoeff n * x ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx)
  intro n
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using
    (mul_le_mul_of_nonneg_right (coeff_abs_le n) (pow_nonneg (abs_nonneg x) n))

private noncomputable def dterm (n : ℕ) (x : ℝ) := ramanujanCoeff n * ((n : ℝ) * x ^ (n - 1))

private theorem monomial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ramanujanCoeff n * y ^ n) (dterm n x) x :=
  (hasDerivAt_pow n x).const_mul _

private theorem dterm_bound {r y : ℝ} (hr : 0 < r) (hy : y ∈ Set.Ioo 0 r) (n : ℕ) :
    ‖dterm n y‖ ≤ (r⁻¹) * ((n : ℝ) * r ^ n) := by
  cases n with
  | zero => simp [dterm]
  | succ k =>
    have hk : 0 ≤ (k.succ : ℝ) := Nat.cast_nonneg _
    simp only [dterm, Nat.succ_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
      abs_pow, abs_of_pos hy.1]
    calc _ ≤ 1 * ((k.succ : ℝ) * r ^ k) :=
            mul_le_mul (coeff_abs_le k.succ)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2.le _) hk)
              (mul_nonneg hk (pow_nonneg hy.1.le _)) zero_le_one
      _ = _ := by rw [pow_succ]; field_simp

private theorem dterm_majorant {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Summable (fun n : ℕ => r⁻¹ * ((n : ℝ) * r ^ n)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.mul_left _

private theorem local_radius {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∈ Set.Ioo 0 r :=
  ⟨(1+x)/2, by linarith, by linarith, hx, by linarith⟩

private theorem series_deriv {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt ramanujanSeries (∑' n : ℕ, dterm n x) x := by
  obtain ⟨r, hr, hr1, hxr⟩ := local_radius hx h1
  have hfun : ramanujanSeries = fun y : ℝ => ∑' n : ℕ, ramanujanCoeff n * y ^ n :=
    funext ramanujanSeries_eq_tsum
  rw [hfun]
  exact hasDerivAt_tsum_of_isPreconnected (dterm_majorant hr hr1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => monomial_deriv n y) (fun n y hy => dterm_bound hr hy n) hxr
    (coeff_summable (by rwa [abs_of_pos hx])) hxr

-- `z ↦ ₃F₂(1/2, 1/4, 3/4; 1, 1; z)` is differentiable on `(0, 1)`.
theorem ramanujanSeries_hasDerivAt {x : ℝ} (h : 0 < x) (hx : x < 1) :
    HasDerivAt ramanujanSeries (deriv ramanujanSeries x) x :=
  (series_deriv h hx).differentiableAt.hasDerivAt

/- Applying the linear operator `a + b x d/dx` multiplies the nth coefficient by `a + b n`. -/
private theorem hasSum_weighted {x : ℝ} (hx : 0 < x) (h1 : x < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (a + b * n) * ramanujanCoeff n * x ^ n)
      (a * ramanujanSeries x + b * x * deriv ramanujanSeries x) := by
  obtain ⟨r, hr, hr1, hxr⟩ := local_radius hx h1
  have hd : Summable (fun n : ℕ => dterm n x) := .of_norm_bounded (dterm_majorant hr hr1)
    (dterm_bound hr hxr)
  have h := ((coeff_summable (by rwa [abs_of_pos hx])).hasSum.mul_left a).add
    (hd.hasSum.mul_left (b * x))
  rw [(series_deriv hx h1).deriv, ramanujanSeries_eq_tsum]
  apply h.congr_fun
  intro n
  cases n <;> simp [dterm, pow_succ]; ring

/- **The 1103 series through `₃F₂` and its derivative.** Let
$$
F(z) = {}_3F_2\Bigl(\tfrac12, \tfrac14, \tfrac34; 1, 1; z\Bigr)
  = \sum_{n \ge 0} \frac{(1/2)_n (1/4)_n (3/4)_n}{(n!)^3} z^n,
$$
the sum of the generalized hypergeometric series with upper parameters $\{1/2, 1/4, 3/4\}$ and
lower parameters $\{1, 1\}$, and let $z = 1/99^4$. Then
$$
\frac{2\sqrt2}{9801} \sum_{n \ge 0} \frac{(4n)!\,(1103 + 26390 n)}{(n!)^4\, 396^{4n}}
  = \frac{2206\sqrt2}{9801} F(z) + \frac{52780\sqrt2}{9801}\, z\, F'(z),
$$
where the left side converges, as a `HasSum` of the scaled terms `ramanujan1103Term n`. -/
theorem hasSum_ramanujan1103_differential :
    let z : ℝ := 1 / 99 ^ 4
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n)
      (2206 * Real.sqrt 2 / 9801 *
          (generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
            ({1, 1} : Multiset ℝ)).sum z +
        52780 * Real.sqrt 2 / 9801 * z *
          deriv (generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
            ({1, 1} : Multiset ℝ)).sum z) := by
  intro z
  apply (hasSum_weighted (x := z) (by norm_num [z]) (by norm_num [z])
    (2206 * Real.sqrt 2 / 9801) (52780 * Real.sqrt 2 / 9801)).congr_fun
  intro n
  rw [ramanujan1103Term_eq_pochhammer, show z ^ n = 1 / (99:ℝ) ^ (4 * n) by
    simp [z, pow_mul], ramanujanCoeff_eq]
  ring

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
