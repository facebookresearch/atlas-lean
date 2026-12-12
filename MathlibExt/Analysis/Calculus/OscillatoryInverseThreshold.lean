/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A threshold for local injectivity at the origin -/

public section

open Set Filter
open scoped Topology

namespace Real

/-- **Oscillatory perturbations of the identity.** For real parameters $c$ and arguments $x$,
let $F_c(x)=x+cx^2\sin(1/x)$ away from zero and $F_c(0)=0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §4.4,
Exercise 4.4.6, p. 179, specifies $c=2$. The parameter family is introduced here. -/
@[expose]
noncomputable def oscillatoryPerturbation (c x : ℝ) : ℝ := x + c * (x ^ 2 * sin x⁻¹)

private theorem flat_term : HasDerivAt (fun x : ℝ => x ^ 2 * sin x⁻¹) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto (fun x : ℝ => x * sin x⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun x : ℝ => |x|)
    · intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : x ≠ 0 := hx
  simp [smul_eq_mul, pow_two, ← mul_assoc, hne]

/-- **Derivative of the oscillatory perturbation.** For every real $c$, the function $F_c$ is
differentiable everywhere. Its derivative at zero is $1$; at a nonzero $x$ it is
$1+c(2x\sin(1/x)-\cos(1/x))$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §4.4, Exercise 4.4.6, p. 179, for differentiability and a positive derivative at zero
when $c=2$. Both displayed evaluations and the parameter version are computed here. -/
theorem hasDerivAt_oscillatoryPerturbation (c x : ℝ) : HasDerivAt (oscillatoryPerturbation c)
    (if x = 0 then 1 else 1 + c * (2 * x * sin x⁻¹ - cos x⁻¹)) x := by
  by_cases hx : x = 0
  · subst x
    change HasDerivAt (fun x : ℝ => x + c * (x ^ 2 * sin x⁻¹)) _ _
    convert (hasDerivAt_id (0 : ℝ)).fun_add (flat_term.const_mul c) using 1 <;> simp
  · simp only [hx, ite_false]
    have h := (hasDerivAt_id x).add
      (((hasDerivAt_pow 2 x).mul ((hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx))).const_mul c)
    convert h using 1
    · funext z
      rfl
    · simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hx]
      ring

private theorem phase_near_zero (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ Ioo 0 r, sin y⁻¹ = sin θ ∧ cos y⁻¹ = cos θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((r⁻¹ - θ) / (2 * π))
  rw [div_lt_iff₀ (by positivity)] at hn
  let t := θ + n * (2 * π)
  have hrt : r⁻¹ < t := by dsimp [t]; linarith
  have ht := (inv_pos.mpr hr).trans hrt
  refine ⟨t⁻¹, ⟨inv_pos.mpr ht, (inv_lt_comm₀ ht hr).mpr hrt⟩, ?_, ?_⟩ <;> simp [t]

-- At a positive phase point where the sine vanishes, differentiate the off-zero slope.
private theorem slope_deriv_at_node (c : ℝ) {y : ℝ} (hy : 0 < y) (hs : sin y⁻¹ = 0) :
    HasDerivAt (fun z : ℝ => 1 + c * (2 * z * sin z⁻¹ - cos z⁻¹))
      (-(2 * (c * cos y⁻¹)) / y) y := by
  have hInv := hasDerivAt_inv hy.ne'
  have h := (((((hasDerivAt_id y).const_mul 2).mul ((hasDerivAt_sin y⁻¹).comp y hInv)).sub
    ((hasDerivAt_cos y⁻¹).comp y hInv)).const_mul c).const_add 1
  convert h using 1
  · funext z
    rfl
  · change -(2 * (c * cos y⁻¹)) / y =
      c * (2 * 1 * sin y⁻¹ + 2 * y * (cos y⁻¹ * -(y ^ 2)⁻¹) - -sin y⁻¹ * -(y ^ 2)⁻¹)
    rw [hs]
    field_simp [hy.ne']
    ring

/-- **Local injectivity threshold for the oscillatory perturbation.** For real $c$, the map
$F_c(x)=x+cx^2\sin(1/x)$, extended by zero at the origin, is injective on some open interval
$(-r,r)$ of positive radius if and only if $|c|<1$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §4.4, Exercise 4.4.6, p. 179, for failure of local invertibility at $c=2$.
The sharp criterion, including the two boundary parameters, is derived here. -/
theorem exists_injOn_oscillatoryPerturbation_iff (c : ℝ) :
    (∃ r > 0, InjOn (oscillatoryPerturbation c) (Ioo (-r) r)) ↔ |c| < 1 := by
  let F := oscillatoryPerturbation c
  have hd (x : ℝ) := hasDerivAt_oscillatoryPerturbation c x
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  constructor
  · rintro ⟨r, hr, hinj⟩
    by_contra! hc
    let s := Icc (-(r / 2)) (r / 2)
    have hsub : s ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hor := hcont.continuousOn.strictMonoOn_of_injOn_Icc' (show -(r / 2) ≤ r / 2 by linarith)
      (hinj.mono hsub)
    have hmono : MonotoneOn F s := by
      rcases hor with h | h
      · exact h.monotoneOn
      · have hz := h.antitoneOn.derivWithin_nonpos (x := 0)
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))] at hz
        have : (1 : ℝ) ≤ 0 := by simpa [F, (hd 0).deriv] using hz
        linarith
    let D (z : ℝ) := 1 + c * (2 * z * sin z⁻¹ - cos z⁻¹)
    have hn {z : ℝ} (hz : z ∈ Ioo 0 (r / 2)) : 0 ≤ D z := by
      have h := hmono.derivWithin_nonneg (x := z)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [hz.1]) hz.2)] at h
      simpa [F, D, (hd z).deriv, ne_of_gt hz.1] using h
    let θ := if 0 ≤ c then 0 else π
    obtain ⟨y, hy, hsin, hcos⟩ := phase_near_zero θ (half_pos hr)
    have hs : sin y⁻¹ = 0 := by rw [hsin]; dsimp [θ]; split <;> simp
    have halign : c * cos y⁻¹ = |c| := by
      rw [hcos]; dsimp [θ]; split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hval : D y = 1 - |c| := by simp [D, hs, ← halign, sub_eq_add_neg]
    have hmin : IsLocalMin D y := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      linarith [hval, hn hz]
    have he := hmin.hasDerivAt_eq_zero (slope_deriv_at_node c hy.1 hs)
    rw [halign] at he
    have := (div_eq_zero_iff.mp he).resolve_right hy.1.ne'
    linarith
  · intro hc
    let r := (1 - |c|) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    refine ⟨r, hr, (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont.continuousOn ?_).injOn⟩
    intro z hz
    rw [isOpen_Ioo.interior_eq] at hz
    change 0 < deriv (oscillatoryPerturbation c) z
    rw [(hd z).deriv]
    split_ifs with h
    · norm_num
    · have hsmall := abs_lt.mpr hz
      have hosc : |c * (2 * z * sin z⁻¹)| ≤ 2 * |z| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_of_le_one_left (by positivity) hc.le).trans
          (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
      have hcos : c * cos z⁻¹ ≤ |c| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      dsimp [r] at hsmall
      nlinarith [neg_abs_le (c * (2 * z * sin z⁻¹))]

end Real
