/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Directional growth from a lower Lipschitz estimate on a convex set

Let `f` be Lipschitz on a convex set `K` and suppose `‖f y - f x‖ > L ‖y - x‖` for some `x ≠ y` in `K`.
Then there are a point `x₀ ∈ K`, a unit direction `e`, a constant `L' > L` and `δ > 0` such that
`x₀ + t e ∈ K` and `‖f (x₀ + t e) - f x₀‖ ≥ L' t` for all `0 < t < δ`.

## Main declarations

* `LipschitzOnWith.exists_unit_direction_growth_of_lt_norm_sub`
-/

@[expose] public section

open Set NNReal

namespace LipschitzOnWith

/-- If `f` is Lipschitz on a convex `K` and, for `L > 0`, `L ‖y - x‖ < ‖f y - f x‖` for
`x ≠ y ∈ K`, some point `x₀ ∈ K` and unit direction `e` give growth
`‖f (x₀ + t e) - f x₀‖ ≥ L' t` for an `L' > L` and all small `t > 0`, with `x₀ + t e ∈ K`. -/
theorem exists_unit_direction_growth_of_lt_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K)
    {f : E → E} {C : ℝ≥0} (hf : LipschitzOnWith C f K)
    {L : ℝ} (hL : 0 < L)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (hLip : L * ‖y - x‖ < ‖f y - f x‖) :
    ∃ x₀ ∈ K, ∃ e : E, ‖e‖ = 1 ∧
      ∃ L' : ℝ, L < L' ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ →
          x₀ + t • e ∈ K ∧ L' * t ≤ ‖f (x₀ + t • e) - f x₀‖ := by
  have hd_pos : (0 : ℝ) < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hd_ne : (‖y - x‖ : ℝ) ≠ 0 := ne_of_gt hd_pos
  set d := ‖y - x‖
  set e := d⁻¹ • (y - x)
  have he_norm : ‖e‖ = 1 := by
    change ‖d⁻¹ • (y - x)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_ne]
  set L' := (L + ‖f y - f x‖ / d) / 2
  have hL'_gt : L < L' := by
    change L < (L + ‖f y - f x‖ / d) / 2; field_simp; linarith
  have hL'd_lt : L' * d < ‖f y - f x‖ := by
    change (L + ‖f y - f x‖ / d) / 2 * d < ‖f y - f x‖; field_simp; linarith
  have hfyx_ne : ‖f y - f x‖ ≠ 0 := ne_of_gt (by linarith [mul_pos hL hd_pos])
  obtain ⟨ρ, hρ_norm, hρ_val⟩ := exists_dual_vector ℝ (f y - f x) hfyx_ne
  have hρ_sub : ρ (f y) - ρ (f x) = ‖f y - f x‖ := by
    rw [← map_sub]; exact_mod_cast hρ_val
  have hde : x + d • e = y := by
    change x + d • (d⁻¹ • (y - x)) = y
    rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]; abel
  have hp_mem : ∀ t, t ∈ Icc (0:ℝ) d → x + t • e ∈ K := by
    intro t ⟨ht0, htd⟩
    have htd_le : t * d⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hd_pos]; linarith
    have htd_nn : 0 ≤ t * d⁻¹ := mul_nonneg ht0 (inv_nonneg.mpr hd_pos.le)
    have h1 : x + t • (d⁻¹ • (y - x)) = (1 - t * d⁻¹) • x + (t * d⁻¹) • y := by
      rw [smul_smul]; module
    exact h1 ▸ hK hx hy (by linarith) htd_nn (by linarith)
  set h : ℝ → ℝ := fun t => ρ (f (x + t • e)) - L' * t
  have hh_contOn : ContinuousOn h (Icc 0 d) := by
    apply ContinuousOn.sub
    · exact ρ.continuous.comp_continuousOn
        (hf.continuousOn.comp (continuous_const.add
          (continuous_id'.smul continuous_const)).continuousOn
          (fun t ht => hp_mem t ht))
    · exact continuousOn_const.mul continuousOn_id
  have hhdiff : h 0 < h d := by
    change ρ (f (x + 0 • e)) - L' * 0 < ρ (f (x + d • e)) - L' * d
    simp only [zero_smul, add_zero, mul_zero, sub_zero]
    rw [hde]; linarith
  set S := Icc (0:ℝ) d ∩ h ⁻¹' (Iic (h 0))
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset isCompact_Icc
      (hh_contOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  have hS_nonempty : S.Nonempty := by
    use 0; constructor
    · exact left_mem_Icc.mpr hd_pos.le
    · exact mem_preimage.mpr (mem_Iic.mpr (le_refl _))
  have ht0_mem : sSup S ∈ S := hS_compact.sSup_mem hS_nonempty
  set t₀ := sSup S
  have ht0_Icc : t₀ ∈ Icc (0:ℝ) d := ht0_mem.1
  have ht0_le_h0 : h t₀ ≤ h 0 := ht0_mem.2
  have hd_notS : d ∉ S := fun ⟨_, hle⟩ => not_le.mpr hhdiff hle
  have ht0_lt_d : t₀ < d :=
    lt_of_le_of_ne ht0_Icc.2 (fun heq => hd_notS (heq ▸ ht0_mem))
  have hh_gt : ∀ s : ℝ, 0 < s → s < d - t₀ → h t₀ < h (t₀ + s) := by
    intro s hs hsd
    have ht_in : t₀ + s ∈ Icc (0:ℝ) d := ⟨by linarith [ht0_Icc.1], by linarith⟩
    have hnotS : t₀ + s ∉ S := fun hmem =>
      not_le.mpr (show t₀ < t₀ + s by linarith) (le_csSup hS_compact.bddAbove hmem)
    have hh_gt_h0 : h 0 < h (t₀ + s) := not_le.mp fun hle => hnotS ⟨ht_in, hle⟩
    linarith
  refine ⟨x + t₀ • e, hp_mem t₀ ⟨ht0_Icc.1, ht0_lt_d.le⟩, e, he_norm, L', hL'_gt,
         d - t₀, by linarith, ?_⟩
  intro s hs hsd
  have heq : x + t₀ • e + s • e = x + (t₀ + s) • e := by rw [add_assoc, ← add_smul]
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hp_mem (t₀ + s) ⟨by linarith [ht0_Icc.1], by linarith⟩
  · rw [heq]
    have hhs : h t₀ < h (t₀ + s) := hh_gt s hs hsd
    have hexp : h (t₀ + s) - h t₀ = ρ (f (x + (t₀ + s) • e)) - ρ (f (x + t₀ • e)) - L' * s := by
      simp only [h]; ring
    have hrho_gt : L' * s < ρ (f (x + (t₀ + s) • e)) - ρ (f (x + t₀ • e)) := by linarith
    have hρ_bound : ∀ v : E, ρ v ≤ ‖v‖ := fun v => by
      calc ρ v ≤ ‖ρ v‖ := le_abs_self _
        _ ≤ ‖ρ‖ * ‖v‖ := ρ.le_opNorm _
        _ = ‖v‖ := by rw [hρ_norm, one_mul]
    calc L' * s ≤ ρ (f (x + (t₀ + s) • e)) - ρ (f (x + t₀ • e)) := le_of_lt hrho_gt
      _ = ρ (f (x + (t₀ + s) • e) - f (x + t₀ • e)) := by rw [← map_sub]
      _ ≤ ‖f (x + (t₀ + s) • e) - f (x + t₀ • e)‖ := hρ_bound _

end LipschitzOnWith
