/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Parameters
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Analytic and arithmetic helpers for the assembly of Maynard's Proposition 4.1

Elementary facts used to assemble Maynard's Proposition 4.1 from its ingredients:

* `exists_forall_coprime_add_primorial`: for shifts missing a residue class modulo every prime
  there is `v₀` with every `v₀ + hᵢ` coprime to the primorial `D#` (Chinese remainder theorem);
* `tendsto_div_of_abs_sub_le`: a main term plus a negligible error;
* `tendsto_div_of_log_squeeze`: passing from von Mangoldt weights to prime indicators;
* `tendsto_log_div_log_of_le`, `tendsto_mul_log_add_three_pow_div_log_pow`,
  `tendsto_zero_of_abs_le_log_pow_mul_rpow_div`, `natLog_two_le_two_mul_log` and
  `log_two_mul_add_le`: growth rates.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), Section 5.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology

/-- **Choice of the residue class `v₀`.** If the shifts `h₀, …, h_{k-1}` miss some residue class
modulo every prime `p`, then for every `D` there is `v₀` with `v₀ + hᵢ` coprime to the
primorial `D#` for every `i` (Chinese remainder theorem; Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Section 2, the choice of `v₀`). -/
theorem exists_forall_coprime_add_primorial {k : ℕ} (h : Fin k → ℕ)
    (hadm : ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i, (h i : ZMod p) ≠ r) (D : ℕ) :
    ∃ v : ℕ, ∀ i, Nat.Coprime (v + h i) (primorial D) := by
  classical
  choose r hr using hadm
  let a : ℕ → ℕ := fun p => if hp : p.Prime then (-(r p hp)).val else 0
  let t : Finset ℕ := {p ∈ range (D + 1) | p.Prime}
  have hs : ∀ p ∈ t, (id p : ℕ) ≠ 0 := fun p hp => (mem_filter.mp hp).2.ne_zero
  have hpw : (t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset a id t hs hpw
  refine ⟨v, fun i => Nat.coprime_of_dvd fun q hq hqv hqW => ?_⟩
  have hqD : q ≤ D := (hq.dvd_primorial_iff).mp hqW
  have hqt : q ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩
  have : Fact q.Prime := ⟨hq⟩
  have h1 : (v : ZMod q) = -(r q hq) := by
    rw [(ZMod.natCast_eq_natCast_iff v (a q) q).mpr (hv q hqt)]
    simp [a, hq]
  have h2 : ((v + h i : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqv
  push_cast at h2
  rw [h1] at h2
  exact hr q hq i (by linear_combination h2)

/-- **Main term plus negligible error.** If `|f N - g N| ≤ e N` eventually, `g N / B N → τ`,
`e N / B N → 0` and `B N > 0` eventually, then `f N / B N → τ`. -/
theorem tendsto_div_of_abs_sub_le {f g e B : ℕ → ℝ} {τ : ℝ}
    (h : ∀ᶠ N in atTop, |f N - g N| ≤ e N) (hg : Tendsto (fun N => g N / B N) atTop (𝓝 τ))
    (he : Tendsto (fun N => e N / B N) atTop (𝓝 0)) (hB : ∀ᶠ N in atTop, 0 < B N) :
    Tendsto (fun N => f N / B N) atTop (𝓝 τ) := by
  have h0 : Tendsto (fun N => (f N - g N) / B N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [h, hB] with N hN hBN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hBN]
    exact div_le_div_of_nonneg_right hN hBN.le
  have := hg.add h0
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards with N
  ring

/-- **From von Mangoldt weights to primes.** Suppose that eventually
`l N · P N ≤ S N ≤ G N · (P N + PP N)` with `B N, l N > 0`, and that `S N / (B N l N) → τ`,
`PP N / B N → 0` and `G N / l N → 1`. Then `P N / B N → τ`. In the application `P` counts
primes, `S` weighs by `Λ`, `PP` counts proper prime powers, `l = log N` and `G = log (2N + h)`. -/
theorem tendsto_div_of_log_squeeze {P S PP B G l : ℕ → ℝ} {τ : ℝ}
    (hlow : ∀ᶠ N in atTop, l N * P N ≤ S N) (hup : ∀ᶠ N in atTop, S N ≤ G N * (P N + PP N))
    (hS : Tendsto (fun N => S N / (B N * l N)) atTop (𝓝 τ))
    (hPP : Tendsto (fun N => PP N / B N) atTop (𝓝 0))
    (hG : Tendsto (fun N => G N / l N) atTop (𝓝 1))
    (hB : ∀ᶠ N in atTop, 0 < B N) (hl : ∀ᶠ N in atTop, 0 < l N) :
    Tendsto (fun N => P N / B N) atTop (𝓝 τ) := by
  have hG' : Tendsto (fun N => l N / G N) atTop (𝓝 1) := by
    simpa using hG.inv₀ one_ne_zero |>.congr' (by
      filter_upwards with N
      simp [inv_div])
  have hGpos : ∀ᶠ N in atTop, 0 < G N := by
    have := hG.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [this, hl] with N hN hlN
    by_contra hc
    rw [not_lt] at hc
    have : G N / l N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hlN.le
    linarith
  have hlowT : Tendsto (fun N => S N / (B N * l N) * (l N / G N) - PP N / B N) atTop
      (𝓝 τ) := by
    simpa using (hS.mul hG').sub hPP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hS ?_ ?_
  · filter_upwards [hup, hB, hl, hGpos] with N hN hBN hlN hGN
    rw [show S N / (B N * l N) * (l N / G N) = S N / (B N * G N) by
      field_simp]
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) hBN]
    calc S N * B N ≤ G N * (P N + PP N) * B N := mul_le_mul_of_nonneg_right hN hBN.le
      _ = (P N + PP N) * (B N * G N) := by ring
  · filter_upwards [hlow, hB, hl] with N hN hBN hlN
    rw [div_le_div_iff₀ hBN (by positivity)]
    calc P N * (B N * l N) = l N * P N * B N := by ring
      _ ≤ S N * B N := mul_le_mul_of_nonneg_right hN hBN.le

/-- **Logarithms of comparable quantities.** If eventually `N ≤ g N ≤ c N` with `c ≥ 1`, then
`log (g N) / log N → 1`. -/
theorem tendsto_log_div_log_of_le {g : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hg : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ g N ∧ g N ≤ c * N) :
    Tendsto (fun N : ℕ => Real.log (g N) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => 1 + Real.log c / Real.log N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (Tendsto.div_atTop (tendsto_const_nhds (x := Real.log c)) hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hg, eventually_ge_atTop 2] with N hN hN2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos hN1
    rw [le_div_iff₀ hl, one_mul]
    exact Real.log_le_log (by linarith) hN.1
  · filter_upwards [hg, eventually_ge_atTop 2] with N hN hN2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos hN1
    rw [div_le_iff₀ hl, add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
    calc Real.log (g N) ≤ Real.log (c * N) := Real.log_le_log (by linarith) hN.2
      _ = Real.log N + Real.log c := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring

/-- **Powers of `log (N + 3)` against a larger power of `log N`.** For every real `C` and natural
`a`, `C (log (N + 3))^a / (log N)^{a+1} → 0`. -/
theorem tendsto_mul_log_add_three_pow_div_log_pow (C : ℝ) (a : ℕ) :
    Tendsto (fun N : ℕ => C * Real.log ((N : ℝ) + 3) ^ a / Real.log N ^ (a + 1)) atTop
      (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun N : ℕ => |C| * 2 ^ a / Real.log N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hlog
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h1 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have h2 : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg h1 a),
    abs_of_pos (pow_pos hl _), div_le_div_iff₀ (pow_pos hl _) hl]
  calc |C| * Real.log ((N : ℝ) + 3) ^ a * Real.log N
      ≤ |C| * (2 * Real.log N) ^ a * Real.log N := by gcongr
    _ = |C| * 2 ^ a * Real.log N ^ (a + 1) := by ring

/-- **Polylogarithmic factors against a power saving.** If eventually
`|f N| ≤ C (log (N + 3))^a (N + 3)^β / N` with `β < 1`, then `f N → 0`. -/
theorem tendsto_zero_of_abs_le_log_pow_mul_rpow_div {f : ℕ → ℝ} {C β : ℝ} {a : ℕ}
    (hβ : β < 1)
    (hf : ∀ᶠ N in atTop, |f N| ≤ C * (Real.log ((N : ℝ) + 3) ^ a * ((N : ℝ) + 3) ^ β / N)) :
    Tendsto f atTop (𝓝 0) := by
  have := (tendsto_log_pow_mul_rpow_div a hβ).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hf) this

/-- **The binary logarithm of a natural number:** `⌊log₂ n⌋ ≤ 2 log n`. -/
theorem natLog_two_le_two_mul_log (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h := Real.natLog_le_logb n 2
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  push_cast at h
  rw [Real.logb, le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **Logarithm of `2N + h`:** for `1 ≤ N` and `h ≤ h₀`,
`log (2N + h) ≤ (log (h₀ + 2) + 1) log (N + 3)`. -/
theorem log_two_mul_add_le (h₀ : ℕ) {N hm : ℕ} (hN : 1 ≤ N) (hhm : hm ≤ h₀) :
    Real.log ((2 * N + hm : ℕ) : ℝ) ≤
      (Real.log ((h₀ : ℝ) + 2) + 1) * Real.log ((N : ℝ) + 3) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hhm' : (hm : ℝ) ≤ h₀ := by exact_mod_cast hhm
  have hℓ := one_le_log_add_three N
  have hc : 0 ≤ Real.log ((h₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)])
  have h1 : ((2 * N + hm : ℕ) : ℝ) ≤ ((h₀ : ℝ) + 2) * ((N : ℝ) + 3) := by
    push_cast; nlinarith
  calc Real.log ((2 * N + hm : ℕ) : ℝ) ≤ Real.log (((h₀ : ℝ) + 2) * ((N : ℝ) + 3)) :=
        Real.log_le_log (by have := (Nat.cast_nonneg hm : (0 : ℝ) ≤ hm); push_cast; linarith) h1
    _ = Real.log ((h₀ : ℝ) + 2) + Real.log ((N : ℝ) + 3) :=
        Real.log_mul (by positivity) (by positivity)
    _ ≤ _ := by nlinarith

end MathlibExt.NumberTheory.MaynardSieve
