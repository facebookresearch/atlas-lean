/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stationary times of an oscillating planar path

All positive stationary times are indexed by the positive integers. The path visits the
horizontal axis at these times, on alternating sides of the origin.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace OscillatoryStationaryPath

private noncomputable abbrev X (t : ℝ) := t ^ 3 * sin t⁻¹
private noncomputable abbrev V (t : ℝ) := 3 * t ^ 2 * sin t⁻¹ - t * cos t⁻¹

/-- **Planar path with accumulating stationary times.**
For $t>0$ set $x(t)=t^3\sin(1/t)$ and $v(t)=3t^2\sin(1/t)-t\cos(1/t)$.
The path is $\gamma(t)=(x(t),t v(t)^2)$, with value $(0,0)$ at $t=0$. The same formula
also defines the path for negative nonzero parameters.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.15, p. 82, defines the path on $[0,1]$. The extension to real parameters is derived here. -/
noncomputable def curve (t : ℝ) : ℝ × ℝ :=
  (t ^ 3 * sin t⁻¹, t * (3 * t ^ 2 * sin t⁻¹ - t * cos t⁻¹) ^ 2)

private noncomputable abbrev W (t : ℝ) := 6 * t ^ 2 * sin t⁻¹ - 4 * t * cos t⁻¹ - sin t⁻¹
private noncomputable abbrev D (t : ℝ) : ℝ × ℝ := (V t, V t ^ 2 + 2 * (V t * W t))

private theorem differentiates {t : ℝ} (ht : t ≠ 0) : HasDerivAt curve (D t) t := by
  have hi := (hasDerivAt_id' t).inv ht
  have hx : HasDerivAt X (V t) t := by
    convert (hasDerivAt_pow 3 t).fun_mul hi.sin using 1
    dsimp [V]; field_simp; ring
  have hv : HasDerivAt V (6 * t * sin t⁻¹ - 4 * cos t⁻¹ - t⁻¹ * sin t⁻¹) t := by
    convert (((hasDerivAt_pow 2 t).const_mul 3).fun_mul hi.sin).sub
      ((hasDerivAt_id' t).fun_mul hi.cos) using 1
    dsimp; field_simp; ring
  apply hx.prodMk
  convert (hasDerivAt_id' t).fun_mul (hv.pow 2) using 1
  dsimp [W]; field_simp

private theorem trig_zero {f : ℝ → ℝ} (hf : Tendsto f (𝓝 0) (𝓝 0)) {g : ℝ → ℝ}
    (hg : ∀ z, |g z| ≤ 1) : Tendsto (fun t => f t * g t⁻¹) (𝓝 0) (𝓝 0) :=
  hf.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun x => hg x⁻¹⟩)

private theorem limits : Tendsto V (𝓝 0) (𝓝 0) ∧ Tendsto D (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
  have hI : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hS := trig_zero (by simpa using hI.pow 2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0))
    abs_sin_le_one
  have hC := trig_zero hI abs_cos_le_one
  have hv : Tendsto V (𝓝 0) (𝓝 0) := by
    unfold V
    simpa [mul_assoc] using (hS.const_mul 3).sub hC
  have hw := ((hS.const_mul 6).sub (hC.const_mul 4))
  have hvw : Tendsto (fun t => V t * W t) (𝓝 0) (𝓝 0) := by
    simpa [W, mul_sub, mul_assoc] using (hv.mul hw).sub (trig_zero hv abs_sin_le_one)
  refine ⟨hv, hv.prodMk_nhds ?_⟩
  simpa [D] using (hv.pow 2).add (hvw.const_mul 2)

private theorem deriv_origin : HasDerivAt curve 0 0 := by
  have hv := limits.1
  have hx : HasDerivAt X 0 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have hs := trig_zero (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).pow 2
      : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0)) abs_sin_le_one
    apply (hs.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    dsimp [X]; simp only [zero_add, inv_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, sub_zero]
    field_simp
  apply hx.prodMk
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hs : Tendsto (fun t => V t ^ 2) (𝓝 0) (𝓝 0) := by simpa using hv.pow 2
  apply (hs.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  change V t ^ 2 = t⁻¹ * ((0 + t) * V (0 + t) ^ 2 - 0 * V 0 ^ 2)
  simp [ht']

/-- **Continuous differentiability through the accumulation point.**
The planar path $\gamma(t)=(x(t),t v(t)^2)$ with $x(t)=t^3\sin(1/t)$ and
$v(t)=3t^2\sin(1/t)-t\cos(1/t)$ for $t\ne0$, and $\gamma(0)=0$, is continuously
differentiable on the real line. Its velocity at the origin is zero.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.2, Exercise 9.2.15(a), p. 82, on the closed unit interval. The two-sided extension and its
explicit zero derivative at the origin are derived here. -/
theorem contDiff_curve : ContDiff ℝ 1 curve ∧ HasDerivAt curve 0 0 := by
  have hd (t : ℝ) : HasDerivAt curve (D t) t := by
    rcases eq_or_ne t 0 with rfl | hn
    · rw [show D 0 = 0 by ext <;> simp [V, W]]
      exact deriv_origin
    · exact differentiates hn
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩, deriv_origin⟩
  rw [funext fun t => (hd t).deriv]
  apply continuous_iff_continuousAt.mpr; intro t
  rcases eq_or_ne t 0 with rfl | hn
  · change Tendsto D (𝓝 0) (𝓝 (D 0))
    rw [show D 0 = 0 by ext <;> simp [V, W]]
    exact limits.2
  · unfold D V W; fun_prop (disch := exact hn)

private noncomputable abbrev phase (s : ℝ) := s - arctan (s / 3)

private theorem phase_mono : StrictMono phase := by
  apply strictMono_of_deriv_pos
  intro s
  have H := (hasDerivAt_id' s).sub ((hasDerivAt_arctan (s / 3)).comp s
    ((hasDerivAt_id' s).div_const 3))
  change 0 < deriv (fun x : ℝ => x - arctan (x / 3)) s
  change HasDerivAt (fun x : ℝ => x - arctan (x / 3)) _ s at H
  rw [H.deriv]
  have h : 0 < 1 + (s / 3) ^ 2 := by positivity
  have h' : 1 / (1 + (s / 3) ^ 2) ≤ 1 := (div_le_one h).mpr (by nlinarith [sq_nonneg (s / 3)])
  linarith

private theorem velocity_zero {t : ℝ} (ht : 0 < t) : deriv curve t = 0 ↔ V t = 0 := by
  rw [(differentiates ht.ne').deriv]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h; simp [D, h]

private theorem phase_iff {t : ℝ} (ht : 0 < t) :
    V t = 0 ↔ ∃ k : ℤ, phase t⁻¹ = k * π := by
  have e : sin (phase t⁻¹) = (3 * sin t⁻¹ - t⁻¹ * cos t⁻¹) /
      (3 * sqrt (1 + (t⁻¹ / 3) ^ 2)) := by
    rw [phase, sin_sub, cos_arctan, sin_arctan]; ring
  have h : 3 * sqrt (1 + (t⁻¹ / 3) ^ 2) ≠ 0 := by positivity
  calc V t = 0 ↔ 3 * sin t⁻¹ - t⁻¹ * cos t⁻¹ = 0 := by
         unfold V; constructor <;> intro H <;> field_simp [ht.ne'] at * <;> nlinarith
       _ ↔ sin (phase t⁻¹) = 0 := by rw [e, div_eq_zero_iff]; simp [h]
       _ ↔ _ := by rw [sin_eq_zero_iff]; exact exists_congr fun _ => eq_comm

private theorem phase_root (k : ℕ) : ∃ s : ℝ, phase s = (k + 1 : ℕ) * π ∧
    (k + 1 : ℕ) * π < s ∧ s < (k + 1 : ℕ) * π + π / 2 := by
  let a : ℝ := (k + 1 : ℕ) * π
  have ha : 0 < a := by dsimp [a]; positivity
  have h₁ : phase a < a := sub_lt_self _ (arctan_pos.mpr (by positivity))
  have h₂ : a < phase (a + π / 2) := by
    dsimp [phase]; linarith [arctan_lt_pi_div_two ((a + π / 2) / 3)]
  have hc : Continuous phase := by unfold phase; fun_prop
  obtain ⟨s, -, he⟩ := intermediate_value_Icc (by linarith [pi_pos] : a ≤ a + π / 2)
    hc.continuousOn (show a ∈ Icc _ _ from ⟨h₁.le, h₂.le⟩)
  exact ⟨s, he, phase_mono.lt_iff_lt.mp (he ▸ h₁), phase_mono.lt_iff_lt.mp (he ▸ h₂)⟩

/-- **Enumeration of all positive stationary times and their alternating horizontal positions.**
There is a strictly decreasing sequence $t_k\in(0,1)$, indexed from $k=0$, tending to zero,
whose range is exactly the set of positive times at which $\gamma'(t)=0$. Here
$\gamma(t)=(t^3\sin(1/t),t(3t^2\sin(1/t)-t\cos(1/t))^2)$. The reciprocal of $t_k$
lies strictly between $(k+1)\pi$ and $(k+1)\pi+\pi/2$. The second coordinate of
$\gamma(t_k)$ is zero, and $(-1)^{k+1}$ times its first coordinate is positive.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.2, Exercise 9.2.15(b,c), p. 82, for times in $[0,1]$. The phase localization, indexing,
and characterization on all positive real parameters are derived here. -/
theorem stationary_times : ∃ T : ℕ → ℝ, StrictAnti T ∧ Tendsto T atTop (𝓝 0) ∧
    (∀ t : ℝ, 0 < t → (deriv curve t = 0 ↔ t ∈ range T)) ∧
    ∀ k, T k ∈ Ioo (0 : ℝ) 1 ∧ (T k)⁻¹ ∈ Ioo ((k + 1 : ℕ) * π) ((k + 1 : ℕ) * π + π / 2) ∧
      (curve (T k)).2 = 0 ∧ 0 < (-1 : ℝ) ^ (k + 1) * (curve (T k)).1 := by
  choose s hs hl hr using phase_root
  have hπ (k : ℕ) : π ≤ (k + 1 : ℕ) * π := by
    calc π = 1 * π := (one_mul _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos k) pi_pos.le
  have hp (k) : 0 < s k := pi_pos.trans_le (hπ k) |>.trans (hl k)
  have hmono : StrictMono s := by
    intro i j hij; apply phase_mono.lt_iff_lt.mp; rw [hs, hs]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) pi_pos
  refine ⟨fun k => (s k)⁻¹, fun i j hij => (inv_lt_inv₀ (hp _) (hp _)).mpr (hmono hij),
    ?_, ?_, ?_⟩
  · apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun k => (hl k).le)
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const pi_pos)
  · intro t ht; rw [velocity_zero ht, phase_iff ht]; constructor
    · rintro ⟨m, hm⟩
      have H : 0 < phase t⁻¹ := by simpa [phase] using phase_mono (inv_pos.mpr ht)
      have hmpos : 0 < (m : ℝ) := pos_of_mul_pos_left (hm ▸ H) pi_pos.le
      have hmz : 0 < m := by exact_mod_cast hmpos
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨m.toNat - 1, by omega⟩
      refine ⟨k, ?_⟩; have he : s k = t⁻¹ := phase_mono.injective (by rw [hs, hm, hk]; norm_cast)
      simp [he]
    · rintro ⟨k, rfl⟩; exact ⟨(k + 1 : ℕ), by simpa using hs k⟩
  · intro k
    have hk : 0 < (s k)⁻¹ := inv_pos.mpr (hp k)
    have hv : V (s k)⁻¹ = 0 := (phase_iff hk).mpr ⟨(k + 1 : ℕ), by simpa using hs k⟩
    have hsin : 0 < sin (arctan (s k / 3)) := sin_pos_of_pos_of_lt_pi
      (arctan_pos.mpr (div_pos (hp k) (by norm_num)))
      (by linarith [arctan_lt_pi_div_two (s k / 3), pi_pos])
    have hh : s k = arctan (s k / 3) + (k + 1 : ℕ) * π := by
      have H := hs k; dsimp [phase] at H; linarith
    have he := congrArg sin hh
    rw [sin_add_nat_mul_pi] at he
    refine ⟨⟨hk, (inv_lt_one₀ (hp k)).mpr (by linarith [pi_gt_three, hπ k, hl k])⟩,
      by simpa using And.intro (hl k) (hr k), ?_, ?_⟩
    · change (s k)⁻¹ * V (s k)⁻¹ ^ 2 = 0; rw [hv]; ring
    change 0 < (-1 : ℝ) ^ (k + 1) * (((s k)⁻¹) ^ 3 * sin ((s k)⁻¹)⁻¹)
    rw [inv_inv, he]
    have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc 0 < ((s k)⁻¹) ^ 3 * sin (arctan (s k / 3)) := mul_pos (pow_pos hk _) hsin
         _ = _ := by linear_combination -((s k)⁻¹) ^ 3 * sin (arctan (s k / 3)) * hsq

end OscillatoryStationaryPath
