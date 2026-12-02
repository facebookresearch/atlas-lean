/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Regular-centre solutions of the index-three Lane–Emden equation

The regular central solution of `θ'' + (2/x) θ' + θ^3 = 0`, `θ(0) = 1`, `θ'(0) = 0`
is equivalent to the Volterra integral equation

  `θ(x) = 1 - ∫₀ˣ s (1 - s/x) θ(s)^3 ds`.

## Main results

* `LaneEmden3.kernel_integral`: `∫₀ˣ s(1 - s/x) ds = x²/6` for `x > 0`.
* `LaneEmden3.T_sub_one_bound`: a priori bound `|Tθ(x) - 1| ≤ M³x²/6` for `|θ| ≤ M`.
* `LaneEmden3.T_lipschitz`: quantitative contraction estimate
  `|Tθ₁(x) - Tθ₂(x)| ≤ (M²x²/2) δ` when `|θᵢ| ≤ M`, `|θ₁ - θ₂| ≤ δ` on `[0,b]`.
* `LaneEmden3.sol_diff_factorial_bound`: for two solutions bounded by `M` on `[0,b]`,
  `|θ₁(x) - θ₂(x)| ≤ 2M (3M²x²/2)ⁿ / n!` for every `n`.
* `LaneEmden3.sol_unique`: two solutions continuous on `[0,b]` agree on `[0,b]`, for every
  `b` (no smallness condition on `b`); `LaneEmden3.sol_unique_global` on `[0,∞)`.
* `LaneEmden3.T_continuousOn`: `T` maps functions continuous on `[0,b]` to functions
  continuous on `[0,b]`.
* `LaneEmden3.exists_local_sol`, `LaneEmden3.exists_unique_local_sol`: a solution exists on
  `[0,1/2]` (Banach fixed point of `T` on the radius-2 ball of `C([0,1/2])`, contraction
  constant `1/2`), satisfies `|θ| ≤ 2` and `|θ(x) - 1| ≤ 4x²/3`, and is unique among
  continuous solutions.
* `LaneEmden3.first_zero_unique`: two positive solutions with first zeros `b` and `c` have
  `b = c` and agree on `[0, b]`.

Existence is only local (`[0,1/2]`); uniqueness holds on every `[0,b]`. The classical
form of the equation is in `PhyslibExt.Astrophysics.LaneEmden.Index3.ODE`.
-/

@[expose] public section

open MeasureTheory intervalIntegral Set Filter Topology

namespace LaneEmden3

/-- The Volterra kernel `s (1 - s/x)`. -/
noncomputable def K (x s : ℝ) : ℝ := s * (1 - s / x)

/-- The Volterra operator. -/
noncomputable def T (θ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - ∫ s in (0 : ℝ)..x, K x s * θ s ^ 3

/-- `θ` is a regular-centre solution on `[0,b]`: continuous there and a fixed point of `T`. -/
def IsSol (b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc 0 b) ∧ ∀ x ∈ Icc (0 : ℝ) b, θ x = T θ x

lemma K_nonneg {x s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) : 0 ≤ K x s := by
  unfold K
  have : s / x ≤ 1 := div_le_one_of_le₀ hsx (hs.trans hsx)
  exact mul_nonneg hs (by linarith)

lemma K_le {x s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) : K x s ≤ s := by
  unfold K
  have : 0 ≤ s / x := div_nonneg hs (hs.trans hsx)
  exact mul_le_of_le_one_right hs (by linarith)

lemma K_continuous (x : ℝ) : Continuous (fun s => K x s) := by
  unfold K; fun_prop

lemma cube_sub_le {a c M : ℝ} (ha : |a| ≤ M) (hc : |c| ≤ M) :
    |a ^ 3 - c ^ 3| ≤ 3 * M ^ 2 * |a - c| := by
  rw [show a ^ 3 - c ^ 3 = (a - c) * (a ^ 2 + a * c + c ^ 2) by ring, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (a + c), sq_nonneg a, sq_nonneg c]
  · nlinarith [sq_nonneg (a - c), sq_nonneg (a + c)]

lemma cube_le {a M : ℝ} (ha : |a| ≤ M) : |a ^ 3| ≤ M ^ 3 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg a) ha 3

lemma intInt_of_contOn {b x : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b))
    (hx : x ∈ Icc (0 : ℝ) b) : IntervalIntegrable f volume 0 x := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx.1]
  exact hf.mono (Icc_subset_Icc le_rfl hx.2)

lemma kernel_integral {x : ℝ} (hx : 0 < x) : ∫ s in (0 : ℝ)..x, K x s = x ^ 2 / 6 := by
  have : (fun s => K x s) = fun s => s - x⁻¹ * s ^ 2 := by
    funext s; unfold K; field_simp
  rw [this, intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const_mul,
    integral_pow]
  · field_simp; ring
  · exact intervalIntegral.intervalIntegrable_id
  · apply Continuous.intervalIntegrable; fun_prop

/-- A priori bound: for `|θ| ≤ M` on `[0,b]`, `|Tθ(x) - 1| ≤ M³ x² / 6`. -/
theorem T_sub_one_bound {b M : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b))
    (hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) b) :
    |T θ x - 1| ≤ M ^ 3 * x ^ 2 / 6 := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0; simp [T]
  unfold T
  rw [show 1 - (∫ s in (0 : ℝ)..x, K x s * θ s ^ 3) - 1 = -(∫ s in (0 : ℝ)..x, K x s * θ s ^ 3)
    by ring, abs_neg]
  have hint : IntervalIntegrable (fun s => K x s * θ s ^ 3) volume 0 x :=
    intInt_of_contOn ((K_continuous x).continuousOn.mul (hθ.pow 3)) hx
  calc |∫ s in (0 : ℝ)..x, K x s * θ s ^ 3|
      ≤ ∫ s in (0 : ℝ)..x, |K x s * θ s ^ 3| := abs_integral_le_integral_abs hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, M ^ 3 * K x s := by
        apply integral_mono_on hx.1 hint.abs
        · apply Continuous.intervalIntegrable
          exact continuous_const.mul (K_continuous x)
        intro s hs
        rw [abs_mul, abs_of_nonneg (K_nonneg hs.1 hs.2), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (cube_le (hM s ⟨hs.1, hs.2.trans hx.2⟩)) (K_nonneg hs.1 hs.2)
    _ = M ^ 3 * x ^ 2 / 6 := by
        rw [intervalIntegral.integral_const_mul, kernel_integral hpos]; ring

/-- Quantitative contraction estimate for the Volterra operator on the `M`-ball. -/
theorem T_lipschitz {b M δ : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn θ₁ (Icc 0 b)) (h₂ : ContinuousOn θ₂ (Icc 0 b))
    (hM₁ : ∀ x ∈ Icc (0 : ℝ) b, |θ₁ x| ≤ M) (hM₂ : ∀ x ∈ Icc (0 : ℝ) b, |θ₂ x| ≤ M)
    (hδ : ∀ x ∈ Icc (0 : ℝ) b, |θ₁ x - θ₂ x| ≤ δ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) b) :
    |T θ₁ x - T θ₂ x| ≤ M ^ 2 * x ^ 2 / 2 * δ := by
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0; simp [T]
  have i1 : IntervalIntegrable (fun s => K x s * θ₁ s ^ 3) volume 0 x :=
    intInt_of_contOn ((K_continuous x).continuousOn.mul (h₁.pow 3)) hx
  have i2 : IntervalIntegrable (fun s => K x s * θ₂ s ^ 3) volume 0 x :=
    intInt_of_contOn ((K_continuous x).continuousOn.mul (h₂.pow 3)) hx
  unfold T
  rw [show (1 - ∫ s in (0 : ℝ)..x, K x s * θ₁ s ^ 3) - (1 - ∫ s in (0 : ℝ)..x, K x s * θ₂ s ^ 3)
      = (∫ s in (0 : ℝ)..x, K x s * θ₂ s ^ 3) - ∫ s in (0 : ℝ)..x, K x s * θ₁ s ^ 3 by ring,
    ← integral_sub i2 i1]
  calc |∫ s in (0 : ℝ)..x, (K x s * θ₂ s ^ 3 - K x s * θ₁ s ^ 3)|
      ≤ ∫ s in (0 : ℝ)..x, |K x s * θ₂ s ^ 3 - K x s * θ₁ s ^ 3| :=
        abs_integral_le_integral_abs hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, (3 * M ^ 2 * δ) * K x s := by
        apply integral_mono_on hx.1 (i2.sub i1).abs
        · apply Continuous.intervalIntegrable
          exact continuous_const.mul (K_continuous x)
        intro s hs
        have hsb : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans hx.2⟩
        have hK := K_nonneg hs.1 hs.2
        rw [← mul_sub, abs_mul, abs_of_nonneg hK, mul_comm]
        apply mul_le_mul_of_nonneg_right _ hK
        calc |θ₂ s ^ 3 - θ₁ s ^ 3| ≤ 3 * M ^ 2 * |θ₂ s - θ₁ s| :=
              cube_sub_le (hM₂ s hsb) (hM₁ s hsb)
          _ ≤ 3 * M ^ 2 * δ := by
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hδ s hsb) (by positivity)
    _ = M ^ 2 * x ^ 2 / 2 * δ := by
        rw [intervalIntegral.integral_const_mul, kernel_integral hpos]; ring

/-- Basic Volterra inequality for the difference of two solutions. -/
private lemma sol_diff_le {b M : ℝ} {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsSol b θ₁) (h₂ : IsSol b θ₂)
    (hM₁ : ∀ x ∈ Icc (0 : ℝ) b, |θ₁ x| ≤ M) (hM₂ : ∀ x ∈ Icc (0 : ℝ) b, |θ₂ x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) b) :
    |θ₁ x - θ₂ x| ≤ ∫ s in (0 : ℝ)..x, 3 * M ^ 2 * s * |θ₁ s - θ₂ s| := by
  have i1 : IntervalIntegrable (fun s => K x s * θ₁ s ^ 3) volume 0 x :=
    intInt_of_contOn ((K_continuous x).continuousOn.mul (h₁.1.pow 3)) hx
  have i2 : IntervalIntegrable (fun s => K x s * θ₂ s ^ 3) volume 0 x :=
    intInt_of_contOn ((K_continuous x).continuousOn.mul (h₂.1.pow 3)) hx
  have e : θ₁ x - θ₂ x = ∫ s in (0 : ℝ)..x, (K x s * θ₂ s ^ 3 - K x s * θ₁ s ^ 3) := by
    rw [h₁.2 x hx, h₂.2 x hx, integral_sub i2 i1]; unfold T; ring
  rw [e]
  calc |∫ s in (0 : ℝ)..x, (K x s * θ₂ s ^ 3 - K x s * θ₁ s ^ 3)|
      ≤ ∫ s in (0 : ℝ)..x, |K x s * θ₂ s ^ 3 - K x s * θ₁ s ^ 3| :=
        abs_integral_le_integral_abs hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, 3 * M ^ 2 * s * |θ₁ s - θ₂ s| := by
        apply integral_mono_on hx.1 (i2.sub i1).abs
        · apply intInt_of_contOn _ hx
          exact (continuousOn_const.mul continuousOn_id).mul ((h₁.1.sub h₂.1).abs)
        intro s hs
        have hsb : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans hx.2⟩
        have hK := K_nonneg hs.1 hs.2
        rw [← mul_sub, abs_mul, abs_of_nonneg hK]
        have hc : |θ₂ s ^ 3 - θ₁ s ^ 3| ≤ 3 * M ^ 2 * |θ₁ s - θ₂ s| := by
          rw [abs_sub_comm (θ₁ s)]; exact cube_sub_le (hM₂ s hsb) (hM₁ s hsb)
        calc K x s * |θ₂ s ^ 3 - θ₁ s ^ 3| ≤ s * (3 * M ^ 2 * |θ₁ s - θ₂ s|) :=
              mul_le_mul (K_le hs.1 hs.2) hc (abs_nonneg _) hs.1
          _ = 3 * M ^ 2 * s * |θ₁ s - θ₂ s| := by ring

/-- Quantitative iterated (Picard–Gronwall) bound for the difference of two solutions. -/
theorem sol_diff_factorial_bound {b M : ℝ} {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsSol b θ₁) (h₂ : IsSol b θ₂)
    (hM₁ : ∀ x ∈ Icc (0 : ℝ) b, |θ₁ x| ≤ M) (hM₂ : ∀ x ∈ Icc (0 : ℝ) b, |θ₂ x| ≤ M) :
    ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) b,
      |θ₁ x - θ₂ x| ≤ 2 * M * ((3 * M ^ 2 * x ^ 2 / 2) ^ n / n.factorial) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    calc |θ₁ x - θ₂ x| ≤ |θ₁ x| + |θ₂ x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM₁ x hx) (hM₂ x hx)
      _ = 2 * M := by ring
  | succ n ih =>
    intro x hx
    set L := 3 * M ^ 2 with hL
    calc |θ₁ x - θ₂ x| ≤ ∫ s in (0 : ℝ)..x, L * s * |θ₁ s - θ₂ s| := sol_diff_le h₁ h₂ hM₁ hM₂ hx
      _ ≤ ∫ s in (0 : ℝ)..x, L * s * (2 * M * ((L * s ^ 2 / 2) ^ n / n.factorial)) := by
          apply integral_mono_on hx.1
          · apply intInt_of_contOn _ hx
            exact (continuousOn_const.mul continuousOn_id).mul ((h₁.1.sub h₂.1).abs)
          · apply Continuous.intervalIntegrable; fun_prop
          intro s hs
          have hsb : s ∈ Icc (0 : ℝ) b := ⟨hs.1, hs.2.trans hx.2⟩
          exact mul_le_mul_of_nonneg_left (ih s hsb) (mul_nonneg (by positivity) hs.1)
      _ = 2 * M * ((L * x ^ 2 / 2) ^ (n + 1) / (n + 1).factorial) := by
          have hfun : (fun s : ℝ => L * s * (2 * M * ((L * s ^ 2 / 2) ^ n / n.factorial)))
              = fun s => (2 * M * L * (L / 2) ^ n / n.factorial) * s ^ (2 * n + 1) := by
            funext s
            ring
          rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
          have : (n.factorial : ℝ) ≠ 0 := by positivity
          rw [Nat.factorial_succ]
          simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
            zero_pow, sub_zero]
          push_cast
          field_simp
          ring

/-- **Regular-centre uniqueness on `[0,b]`** for every `b` (no smallness assumption):
two solutions of the Volterra equation that are continuous on `[0,b]` coincide there. -/
theorem sol_unique {b : ℝ} {θ₁ θ₂ : ℝ → ℝ} (h₁ : IsSol b θ₁) (h₂ : IsSol b θ₂) :
    ∀ x ∈ Icc (0 : ℝ) b, θ₁ x = θ₂ x := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.1
  set M := max C₁ C₂
  have hM₁ : ∀ x ∈ Icc (0 : ℝ) b, |θ₁ x| ≤ M := fun x hx =>
    (Real.norm_eq_abs _ ▸ hC₁ x hx).trans (le_max_left _ _)
  have hM₂ : ∀ x ∈ Icc (0 : ℝ) b, |θ₂ x| ≤ M := fun x hx =>
    (Real.norm_eq_abs _ ▸ hC₂ x hx).trans (le_max_right _ _)
  intro x hx
  have hb := sol_diff_factorial_bound h₁ h₂ hM₁ hM₂
  have ht : Tendsto (fun n : ℕ => 2 * M * ((3 * M ^ 2 * x ^ 2 / 2) ^ n / n.factorial))
      atTop (𝓝 (2 * M * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul _
  rw [mul_zero] at ht
  have h0 : |θ₁ x - θ₂ x| ≤ 0 := ge_of_tendsto' ht (fun n => hb n x hx)
  have := abs_nonpos_iff.mp h0
  linarith

/-- **Global uniqueness**: two solutions continuous on `[0,∞)` coincide on `[0,∞)`. -/
theorem sol_unique_global {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn θ₁ (Ici 0)) (h₂ : ContinuousOn θ₂ (Ici 0))
    (e₁ : ∀ x, 0 ≤ x → θ₁ x = T θ₁ x) (e₂ : ∀ x, 0 ≤ x → θ₂ x = T θ₂ x) :
    ∀ x, 0 ≤ x → θ₁ x = θ₂ x := by
  intro x hx
  have s₁ : IsSol x θ₁ := ⟨h₁.mono Icc_subset_Ici_self, fun y hy => e₁ y hy.1⟩
  have s₂ : IsSol x θ₂ := ⟨h₂.mono Icc_subset_Ici_self, fun y hy => e₂ y hy.1⟩
  exact sol_unique s₁ s₂ x ⟨hx, le_rfl⟩

/-! ## Continuity of the Volterra operator -/

/-- For `θ` continuous on `[0,b]`, `Tθ` is continuous on `[0,b]` (including the centre). -/
theorem T_continuousOn {b : ℝ} {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc 0 b)) :
    ContinuousOn (T θ) (Icc 0 b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ
  have hM : ∀ x ∈ Icc (0 : ℝ) b, |θ x| ≤ C := fun x hx => Real.norm_eq_abs _ ▸ hC x hx
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0
    have hT0 : T θ 0 = 1 := by simp [T]
    rw [ContinuousWithinAt, hT0, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun y : ℝ => C ^ 3 * y ^ 2 / 6) (𝓝[Icc 0 b] 0) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => C ^ 3 * y ^ 2 / 6) (𝓝 0) (𝓝 (C ^ 3 * 0 ^ 2 / 6)) :=
        ((continuous_const.mul (continuous_pow 2)).div_const 6).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    exact T_sub_one_bound hθ hM hy
  · have hb : 0 ≤ b := hx.1.trans hx.2
    have hg1 : ContinuousOn (fun s => s * θ s ^ 3) (Icc 0 b) := continuousOn_id.mul (hθ.pow 3)
    have hg2 : ContinuousOn (fun s => s ^ 2 * θ s ^ 3) (Icc 0 b) :=
      (continuousOn_id.pow 2).mul (hθ.pow 3)
    have hP : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 b) →
        ContinuousOn (fun y => ∫ s in (0 : ℝ)..y, g s) (Icc 0 b) := by
      intro g hg
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0)
        (intInt_of_contOn hg ⟨hb, le_rfl⟩) (by rw [uIcc_of_le hb]; exact ⟨le_rfl, hb⟩)
      rwa [uIcc_of_le hb] at this
    have hrepr : ∀ y ∈ Icc (0 : ℝ) b, T θ y =
        1 - ((∫ s in (0 : ℝ)..y, s * θ s ^ 3) - y⁻¹ * ∫ s in (0 : ℝ)..y, s ^ 2 * θ s ^ 3) := by
      intro y hy
      unfold T
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (intInt_of_contOn hg1 hy) ((intInt_of_contOn hg2 hy).const_mul _)]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      simp only [K]
      ring
    apply ContinuousWithinAt.congr _ hrepr (hrepr x hx)
    apply continuousWithinAt_const.sub
    apply (hP _ hg1 x hx).sub
    exact (continuousWithinAt_id.inv₀ hpos.ne').mul (hP _ hg2 x hx)

/-! ## Local existence on `[0, 1/2]` by the Banach fixed-point theorem -/

/-- Extension of a continuous function on `[0,1/2]` to `ℝ` (constant outside). -/
private noncomputable def ext (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) : ℝ → ℝ :=
  IccExtend (by norm_num : (0 : ℝ) ≤ 1 / 2) f

private lemma ext_cont (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) : Continuous (ext f) :=
  f.continuous.Icc_extend'

private lemma ext_mem (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    ext f x = f ⟨x, hx⟩ :=
  IccExtend_of_mem _ _ hx

private lemma ext_abs_le (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    |ext f x| ≤ ‖f‖ := by
  rw [ext_mem f hx, ← Real.norm_eq_abs]; exact f.norm_coe_le_norm _

/-- The Volterra operator acting on `C([0,1/2], ℝ)`. -/
private noncomputable def Φ (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) : C(Icc (0 : ℝ) (1 / 2), ℝ) :=
  ⟨fun x => T (ext f) x, (T_continuousOn (ext_cont f).continuousOn).domRestrict⟩

private lemma Φ_apply (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) (x : Icc (0 : ℝ) (1 / 2)) :
    Φ f x = T (ext f) x := rfl

private lemma Φ_self {f : C(Icc (0 : ℝ) (1 / 2), ℝ)} (hf : ‖f‖ ≤ 2) : ‖Φ f‖ ≤ 2 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro x
  rw [Φ_apply, Real.norm_eq_abs]
  have h := T_sub_one_bound (M := 2) (ext_cont f).continuousOn
    (fun y hy => (ext_abs_le f hy).trans hf) x.2
  obtain ⟨hx0, hx1⟩ := x.2
  have hx2 : (x : ℝ) ^ 2 ≤ 1 / 4 := by nlinarith
  rw [abs_le] at h ⊢
  constructor <;> nlinarith

private lemma Φ_contr {f g : C(Icc (0 : ℝ) (1 / 2), ℝ)} (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2) :
    ‖Φ f - Φ g‖ ≤ 1 / 2 * ‖f - g‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [ContinuousMap.sub_apply, Φ_apply, Φ_apply, Real.norm_eq_abs]
  have hδ : ∀ y ∈ Icc (0 : ℝ) (1 / 2), |ext f y - ext g y| ≤ ‖f - g‖ := by
    intro y hy
    rw [ext_mem f hy, ext_mem g hy, ← ContinuousMap.sub_apply, ← Real.norm_eq_abs]
    exact (f - g).norm_coe_le_norm _
  have h := T_lipschitz (M := 2) (ext_cont f).continuousOn (ext_cont g).continuousOn
    (fun y hy => (ext_abs_le f hy).trans hf) (fun y hy => (ext_abs_le g hy).trans hg) hδ x.2
  obtain ⟨hx0, hx1⟩ := x.2
  have hx2 : (x : ℝ) ^ 2 ≤ 1 / 4 := by nlinarith
  have hn : 0 ≤ ‖f - g‖ := norm_nonneg _
  calc _ ≤ 2 ^ 2 * (x : ℝ) ^ 2 / 2 * ‖f - g‖ := h
    _ ≤ 1 / 2 * ‖f - g‖ := by nlinarith

/-- The closed ball of radius `2` in `C([0,1/2], ℝ)`. -/
private noncomputable abbrev B : Set C(Icc (0 : ℝ) (1 / 2), ℝ) := Metric.closedBall 0 2

/-- `Φ` restricted to the ball `B`. -/
private noncomputable def ΦB (f : B) : B :=
  ⟨Φ f, mem_closedBall_zero_iff.mpr (Φ_self (mem_closedBall_zero_iff.mp f.2))⟩

private lemma ΦB_contracting : ContractingWith (1 / 2 : NNReal) ΦB := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  have := Φ_contr (mem_closedBall_zero_iff.mp f.2) (mem_closedBall_zero_iff.mp g.2)
  simpa [ΦB] using this

/-- **Local existence** of a regular-centre solution on `[0, 1/2]`, with `|θ| ≤ 2`. -/
theorem exists_local_sol :
    ∃ θ : ℝ → ℝ, IsSol (1 / 2) θ ∧ ∀ x ∈ Icc (0 : ℝ) (1 / 2), |θ x| ≤ 2 := by
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  set f := ΦB_contracting.fixedPoint ΦB
  have hfix : ΦB f = f := ΦB_contracting.fixedPoint_isFixedPt
  have h1 : Φ (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) = f := congrArg Subtype.val hfix
  refine ⟨ext f, ⟨(ext_cont _).continuousOn, ?_⟩,
    fun x hx => (ext_abs_le _ hx).trans (mem_closedBall_zero_iff.mp f.2)⟩
  intro x hx
  rw [ext_mem _ hx]
  calc (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) ⟨x, hx⟩ = Φ (f : C(Icc (0 : ℝ) (1 / 2), ℝ)) ⟨x, hx⟩ := by
        rw [h1]
    _ = T (ext f) x := rfl

/-- **Local existence and uniqueness** on `[0,1/2]`, with the quantitative centre estimate
`|θ(x) - 1| ≤ 4x²/3`. Uniqueness is among all solutions continuous on `[0,1/2]`. -/
theorem exists_unique_local_sol :
    ∃ θ : ℝ → ℝ, IsSol (1 / 2) θ ∧ (∀ x ∈ Icc (0 : ℝ) (1 / 2), |θ x| ≤ 2) ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 2), |θ x - 1| ≤ 4 * x ^ 2 / 3) ∧
      (∀ θ' : ℝ → ℝ, IsSol (1 / 2) θ' → ∀ x ∈ Icc (0 : ℝ) (1 / 2), θ' x = θ x) := by
  obtain ⟨θ, hs, hb⟩ := exists_local_sol
  refine ⟨θ, hs, hb, fun x hx => ?_, fun θ' hs' => sol_unique hs' hs⟩
  have h := T_sub_one_bound hs.1 hb hx
  rw [← hs.2 x hx] at h
  calc |θ x - 1| ≤ 2 ^ 3 * x ^ 2 / 6 := h
    _ = 4 * x ^ 2 / 3 := by ring

private lemma restrict_sol {θ : ℝ → ℝ} {b c : ℝ} (h : IsSol b θ) (hcb : c ≤ b) :
    IsSol c θ :=
  ⟨h.1.mono (Icc_subset_Icc_right hcb), fun _ hx => h.2 _ (Icc_subset_Icc_right hcb hx)⟩

/-- Two positive regular Volterra solutions vanish at the same first zero and agree
on the whole interval through the surface; values after the surface are not compared. -/
theorem first_zero_unique {θ η : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hθ : IsSol b θ) (hη : IsSol c η)
    (hp : ∀ x ∈ Ico 0 b, 0 < θ x) (hq : ∀ x ∈ Ico 0 c, 0 < η x)
    (hz : θ b = 0) (hw : η c = 0) : b = c ∧ EqOn θ η (Icc 0 b) := by
  rcases lt_trichotomy b c with h | rfl | h
  · have he := sol_unique hθ (restrict_sol hη h.le) b ⟨hb.le, le_rfl⟩
    exact False.elim ((hq b ⟨hb.le, h⟩).ne' (he.symm.trans hz))
  · exact ⟨rfl, fun x hx => sol_unique hθ hη x hx⟩
  · have he := sol_unique (restrict_sol hθ h.le) hη c ⟨hc.le, le_rfl⟩
    exact False.elim ((hp c ⟨hc.le, h⟩).ne' (he.trans hw))

end LaneEmden3

end
