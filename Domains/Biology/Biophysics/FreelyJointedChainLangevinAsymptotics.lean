/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FreelyJointedChainPartitionFunctionAndMeanExtension
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Weak- and strong-force limits of the freely jointed chain

`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.langevin_asymptotics` gives the limits of
the Langevin function `L(φ) = coth φ - 1/φ` and of the force–extension law
`⟨r⟩(f) = n ℓ L(f ℓ / (k_B T))`: as `φ → 0`, `L(φ) = φ/3 + O(φ³)`, so the chain is a linear spring
`⟨r⟩(f) = n ℓ² f / (3 k_B T) + O(f³)` with inverse `f = 3 k_B T ⟨r⟩(f) / (n ℓ²) + O(⟨r⟩(f)³)`;
as `φ → ∞`, `L(φ) = 1 - 1/φ + o(1/φ)`.

The small-force bound writes `L(φ) - φ/3` as `(3φ cosh φ - 3 sinh φ - φ² sinh φ) / (3 φ sinh φ)`,
bounds the numerator by `|φ|⁵` on `|φ| ≤ 1` with the degree-six Taylor bound for `exp`, and the
denominator from below by `3φ²`. The large-force limit uses `coth φ - 1 = e^{-φ} / sinh φ`.

Sources: W. Kuhn and F. Grün, "Beziehungen zwischen elastischen Konstanten und
Dehnungsdoppelbrechung hochelastischer Stoffe", Kolloid-Z. 101 (1942) 248–271; the derivation
as stated in A. Tokmakoff, *Concepts in Biophysical Chemistry* (open textbook, University of
Chicago), Section 9.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.FreelyJointedChainWanted

open Filter Topology Asymptotics Finset

/-- The numerator `3x cosh x - 3 sinh x - x² sinh x` of `L(x) - x/3` is at most `|x|⁵` in absolute
value for `|x| ≤ 1`, from the degree-six Taylor bound for `exp`. -/
private lemma num_bound {x : ℝ} (hx : |x| ≤ 1) :
    |3 * x * Real.cosh x - 3 * Real.sinh x - x ^ 2 * Real.sinh x| ≤ |x| ^ 5 := by
  have hx' : |-x| ≤ 1 := by rwa [abs_neg]
  have h1 : |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720)| ≤ |x| ^ 7 / 4410 := by
    have h := Real.exp_bound hx (n := 7) (by norm_num)
    have e : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) =
        ∑ i ∈ range 7, x ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [e]
    calc _ ≤ _ := h
      _ = _ := by norm_num [Nat.factorial]; ring
  have h2 : |Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
      x ^ 6 / 720)| ≤ |x| ^ 7 / 4410 := by
    have h := Real.exp_bound hx' (n := 7) (by norm_num)
    have e : (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) =
        ∑ i ∈ range 7, (-x) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [e]
    calc _ ≤ _ := h
      _ = _ := by rw [abs_neg]; norm_num [Nat.factorial]; ring
  rw [Real.cosh_eq, Real.sinh_eq]
  generalize Real.exp x = E1 at h1 ⊢
  generalize Real.exp (-x) = E2 at h2 ⊢
  obtain ⟨a, rfl⟩ : ∃ a, E1 = (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720) + a := ⟨_, (add_sub_cancel _ E1).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, E2 = (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
      x ^ 6 / 720) + b := ⟨_, (add_sub_cancel _ E2).symm⟩
  rw [add_sub_cancel_left] at h1 h2
  have ht0 : 0 ≤ |x| := abs_nonneg x
  have hxx : |x| ^ 2 ≤ 1 := pow_le_one₀ ht0 hx
  have h57 : |x| ^ 7 ≤ |x| ^ 5 := pow_le_pow_of_le_one ht0 hx (by norm_num)
  have e1 : |3 * x * (a + b) / 2| ≤ 3 * |x| * (|a| + |b|) / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    gcongr
    exact abs_add_le a b
  have e2 : |3 * (a - b) / 2| ≤ 3 * (|a| + |b|) / 2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    gcongr
    exact abs_sub a b
  have e3 : |x ^ 2 * (a - b) / 2| ≤ |x| ^ 2 * (|a| + |b|) / 2 := by
    rw [abs_div, abs_mul, abs_two, abs_pow]
    gcongr
    exact abs_sub a b
  have e4 : |-(x ^ 5 / 15) - x ^ 7 / 240| ≤ |x| ^ 5 / 15 + |x| ^ 7 / 240 := by
    calc _ ≤ |-(x ^ 5 / 15)| + |x ^ 7 / 240| := abs_sub _ _
      _ = _ := by rw [abs_neg, abs_div, abs_div, abs_pow, abs_pow]; norm_num
  have key : 3 * x * (((1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) +
      a + ((1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) + b)) / 2) -
      3 * (((1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) + a -
      ((1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) + b)) / 2) -
      x ^ 2 * (((1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) + a -
      ((1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720) + b)) / 2) =
      (-(x ^ 5 / 15) - x ^ 7 / 240) +
        ((3 * x * (a + b) / 2 - 3 * (a - b) / 2) - x ^ 2 * (a - b) / 2) := by ring
  rw [key]
  have hab : |a| + |b| ≤ 2 * (|x| ^ 7 / 4410) := by linarith
  have hab0 : 0 ≤ |a| + |b| := by positivity
  calc _ ≤ |-(x ^ 5 / 15) - x ^ 7 / 240| +
        (|3 * x * (a + b) / 2| + |3 * (a - b) / 2| + |x ^ 2 * (a - b) / 2|) := by
        have := abs_add_le (-(x ^ 5 / 15) - x ^ 7 / 240)
          ((3 * x * (a + b) / 2 - 3 * (a - b) / 2) - x ^ 2 * (a - b) / 2)
        have := abs_sub (3 * x * (a + b) / 2 - 3 * (a - b) / 2) (x ^ 2 * (a - b) / 2)
        have := abs_sub (3 * x * (a + b) / 2) (3 * (a - b) / 2)
        linarith
    _ ≤ (|x| ^ 5 / 15 + |x| ^ 7 / 240) +
        (3 * |x| * (|a| + |b|) / 2 + 3 * (|a| + |b|) / 2 + |x| ^ 2 * (|a| + |b|) / 2) := by
        linarith
    _ ≤ |x| ^ 5 := by nlinarith

private lemma sq_le_mul_sinh (x : ℝ) : x ^ 2 ≤ x * Real.sinh x := by
  rcases le_total 0 x with hx | hx
  · have := Real.self_le_sinh_iff.mpr hx
    nlinarith
  · have := Real.sinh_le_self_iff.mpr hx
    nlinarith

private lemma langevin_sub_isBigO :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  by_cases h0 : x = 0
  · subst h0
    simp [langevin]
  have hs : 0 < x * Real.sinh x := lt_of_lt_of_le (by positivity) (sq_le_mul_sinh x)
  have hsinh : Real.sinh x ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact lt_irrefl 0 hs
  have hrepr : langevin x - x / 3 =
      (3 * x * Real.cosh x - 3 * Real.sinh x - x ^ 2 * Real.sinh x) / (3 * (x * Real.sinh x)) := by
    simp only [langevin, h0, ↓reduceIte]
    field_simp
  rw [hrepr, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 * (x * Real.sinh x))]
  rw [div_le_iff₀ (by positivity)]
  have hn := num_bound hx
  have hq := sq_le_mul_sinh x
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  calc _ ≤ |x| ^ 5 := hn
    _ = |x| ^ 3 * x ^ 2 := by rw [← hx2]; ring
    _ ≤ |x| ^ 3 * (3 * (x * Real.sinh x)) := by
        gcongr
        nlinarith

/-- For `x ≥ 1`, `(L(x) - (1 - 1/x)) / (1/x) = x e^{-x} / sinh x`. -/
private lemma langevin_tail_ratio {x : ℝ} (hx : 1 ≤ x) :
    (langevin x - (1 - 1 / x)) / (1 / x) = x * (Real.exp (-x) / Real.sinh x) := by
  have hx0 : x ≠ 0 := by positivity
  have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
  simp only [langevin, hx0, ↓reduceIte]
  rw [← Real.cosh_sub_sinh]
  field_simp
  ring

private lemma langevin_sub_one_sub_inv_isLittleO :
    (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  have hlim : Tendsto (fun φ : ℝ => φ * Real.exp (-φ)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  rw [isLittleO_iff_tendsto']
  · refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hsinh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
      rw [langevin_tail_ratio hx]
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hsinh : 1 ≤ Real.sinh x := le_trans hx (Real.self_le_sinh_iff.mpr (by linarith))
      rw [langevin_tail_ratio hx]
      gcongr
      exact div_le_self (Real.exp_pos _).le hsinh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h
    exact absurd h (by positivity)

/-- `x = O(L(x))` as `x → 0`. -/
private lemma id_isBigO_langevin : (fun x : ℝ => x) =O[𝓝 0] langevin := by
  have hid : (fun x : ℝ => x) =O[𝓝 0] (fun x => x / 3) :=
    IsBigO.of_bound 3 (Eventually.of_forall fun x => by
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [abs_nonneg x])
  have h3 : (fun x : ℝ => x ^ 3) =o[𝓝 0] (fun x => x / 3) :=
    (isLittleO_pow_id (by norm_num : 1 < 3)).trans_isBigO hid
  have h := (langevin_sub_isBigO.trans_isLittleO h3).right_isBigO_add
  have h' : (fun x : ℝ => x / 3) =O[𝓝 0] langevin := h.congr_right (by intro x; ring)
  exact (h'.const_mul_left 3).congr_left (by intro x; ring)

/-- **Weak- and strong-force limits** (Tokmakoff, Section 9.3). As `φ → 0`,
`L(φ) - φ/3 = O(φ³)`, hence (for `k_B, T, ℓ > 0`, `n : ℕ` and a unit vector `e`)
`⟨r⟩(f) - n ℓ² f / (3 k_B T) = O(f³)` as `f → 0`, and if moreover `n > 0`, the inverse spring
law `f - 3 k_B T ⟨r⟩(f) / (n ℓ²) = O(⟨r⟩(f)³)` as `f → 0`. As `φ → ∞`,
`L(φ) - (1 - 1/φ) = o(1/φ)`.

Source: Kuhn and Grün (1942); Tokmakoff, Section 9.3. -/
public theorem langevin_asymptotics (n : ℕ) (kB T ℓ : ℝ) (hkB : 0 < kB) (hT : 0 < T)
    (hℓ : 0 < ℓ) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    (fun φ => langevin φ - φ / 3) =O[𝓝 0] (fun φ => φ ^ 3) ∧
      (fun f => meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T)) =O[𝓝 0]
        (fun f => f ^ 3) ∧
      (0 < n → (fun f => f - 3 * kB * T * meanExtension n kB T ℓ e f / (n * ℓ ^ 2)) =O[𝓝 0]
        (fun f => meanExtension n kB T ℓ e f ^ 3)) ∧
      (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) := by
  have hβ : kB * T ≠ 0 := (mul_pos hkB hT).ne'
  have hR : ∀ f, meanExtension n kB T ℓ e f = n * ℓ * langevin (f * ℓ / (kB * T)) := fun f =>
    (partitionFunction_and_meanExtension n kB T ℓ hkB hT hℓ e he f).2.2
  set c : ℝ := ℓ / (kB * T) with hc
  have hc0 : c ≠ 0 := div_ne_zero hℓ.ne' hβ
  have hg : Tendsto (fun f : ℝ => f * ℓ / (kB * T)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun f : ℝ => f * ℓ / (kB * T)) := by fun_prop
    simpa using this.tendsto 0
  -- the weak-force expansion of the mean extension
  have h2 : (fun f => meanExtension n kB T ℓ e f - n * ℓ ^ 2 * f / (3 * kB * T)) =O[𝓝 0]
      (fun f => f ^ 3) := by
    have hcomp := langevin_sub_isBigO.comp_tendsto hg
    have hpow : (fun f : ℝ => (f * ℓ / (kB * T)) ^ 3) =O[𝓝 0] (fun f => f ^ 3) :=
      ((isBigO_refl (fun f : ℝ => f ^ 3) _).const_mul_left (c ^ 3)).congr_left
        (by intro f; simp only [hc]; ring)
    refine ((hcomp.trans hpow).const_mul_left ((n : ℝ) * ℓ)).congr_left ?_
    intro f
    simp only [Function.comp_apply, hR]
    field_simp
  refine ⟨langevin_sub_isBigO, h2, fun hn => ?_, langevin_sub_one_sub_inv_isLittleO⟩
  have hnℓ : (n : ℝ) * ℓ ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') hℓ.ne'
  have hlhs : (fun f => f - 3 * kB * T * meanExtension n kB T ℓ e f / (n * ℓ ^ 2)) =O[𝓝 0]
      (fun f => f ^ 3) := by
    refine (h2.const_mul_left (-(3 * kB * T) / (n * ℓ ^ 2))).congr_left ?_
    intro f
    field_simp
    ring
  -- `f = O(⟨r⟩(f))`
  have hf : (fun f : ℝ => f) =O[𝓝 0] (fun f => meanExtension n kB T ℓ e f) := by
    have h1 := id_isBigO_langevin.comp_tendsto hg
    have h1' : (fun f : ℝ => f) =O[𝓝 0] (fun f => langevin (f * ℓ / (kB * T))) :=
      (h1.const_mul_left c⁻¹).congr_left (by
        intro f
        simp only [Function.comp_apply, hc]
        field_simp)
    refine h1'.trans (((isBigO_refl (fun f => meanExtension n kB T ℓ e f) _).const_mul_left
      ((n : ℝ) * ℓ)⁻¹).congr_left ?_)
    intro f
    rw [hR]
    field_simp
  exact hlhs.trans (hf.pow 3)

end WantedExt.Biology.Biophysics.FreelyJointedChainWanted
