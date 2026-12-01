/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.MaximumNimJosephus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logarithmic bounds for Maximum Nim iterates

For natural numbers `k ≥ 2` and `n ≥ 1`, the floor and ceiling of two logarithms bound the
iteration counts on opposite sides of the threshold `n * (k - 1)` starting at `k - 1`.
The affine bounds of Lemma 7 propagate by monotonicity, after which a logarithm to base
`k / (k - 1)` converts the power bounds into iteration counts.

## References

* Shoei Takahashi, Hikaru Manabe, and Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
  INTEGERS 24 (2024), Article G5, pp. 1–16, Lemma 7 (pp. 14–15) and Lemma 8 (p. 15).
  https://math.colgate.edu/~integers/yg5/yg5.pdf
-/

namespace MetaMathlibExt

/-- **Logarithmic bounds on the iterates of h_k.** Let $k \ge 2$ and $n \ge 1$ be natural numbers,
let $h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ on natural numbers, write $h_k^p$ for its $p$-fold
iterate, and let
$$v = \frac{\log n}{\log k - \log(k-1)}, \qquad w = \frac{\log(n+1) - \log 2}{\log k - \log(k-1)},$$
where $\log$ is the natural logarithm. Then
$$h_k^{\lfloor w \rfloor}(k-1) \le n(k-1) \le h_k^{\lceil v \rceil}(k-1).$$

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Lemma 8 (`integers-2024-G5-lem-8`). -/
public theorem maximumNimH_iterate_floor_le_mul_le_iterate_ceil (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let v : ℝ := Real.log n / (Real.log k - Real.log (k - 1))
    let w : ℝ := (Real.log (n + 1) - Real.log 2) / (Real.log k - Real.log (k - 1))
    Nat.iterate (maximumNimH k) (Nat.floor w) (k - 1) ≤ n * (k - 1) ∧
      n * (k - 1) ≤ Nat.iterate (maximumNimH k) (Nat.ceil v) (k - 1) := by
  intro v w
  let d : ℝ := (k : ℝ) - 1
  let a : ℝ := (k : ℝ) / d
  have hdCast : ((k - 1 : ℕ) : ℝ) = d := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hkReal : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hd : 0 < d := sub_pos.mpr hkReal
  have ha : 1 < a := (lt_div_iff₀ hd).mpr (by rw [one_mul]; exact sub_lt_self _ zero_lt_one)
  let hMinus : ℝ → ℝ := fun x => x + x / d
  let hPlus : ℝ → ℝ := fun x => hMinus x + 1
  obtain ⟨hMinus_eq, hPlus_eq, hStep⟩ := maximumNimH_iterate_bounds k hk
  have hMono : Monotone hMinus := fun _ _ h =>
    add_le_add h (div_le_div_of_nonneg_right h hd.le)
  have iter (p : ℕ) :
      Nat.iterate hMinus p (↑(k - 1 : ℕ)) ≤ ↑(Nat.iterate (maximumNimH k) p (k - 1)) ∧
      ↑(Nat.iterate (maximumNimH k) p (k - 1)) ≤ Nat.iterate hPlus p (↑(k - 1 : ℕ)) := by
    induction p with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ p ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨(hMono ih.1).trans (hStep _).1,
        (hStep _).2.trans (add_le_add (hMono ih.2) le_rfl)⟩
  have envelope (p : ℕ) :
      a ^ p * d ≤ ↑(Nat.iterate (maximumNimH k) p (k - 1)) ∧
      ↑(Nat.iterate (maximumNimH k) p (k - 1)) ≤ a ^ p * (d + d) - d := by
    have h := iter p
    rw [show Nat.iterate hMinus p (↑(k - 1 : ℕ)) = a ^ p * ↑(k - 1 : ℕ) from hMinus_eq _ _,
      show Nat.iterate hPlus p (↑(k - 1 : ℕ)) =
        a ^ p * ((↑(k - 1 : ℕ) : ℝ) + k - 1) - d from hPlus_eq _ _, hdCast, add_sub_assoc] at h
    exact h
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRatio : (1 : ℝ) ≤ (n + 1) / 2 := by linarith only [hnReal]
  have hLog : Real.log a = Real.log k - Real.log ((k : ℝ) - 1) :=
    Real.log_div (ne_of_gt (zero_lt_one.trans hkReal)) hd.ne'
  have hv : v = Real.logb a n := by simp only [v, Real.logb, hLog]
  have hw : w = Real.logb a ((n + 1) / 2) := by
    have hnPlus : (n : ℝ) + 1 ≠ 0 := by linarith only [hnReal]
    simp only [w, Real.logb, hLog, Real.log_div hnPlus (by norm_num : (2 : ℝ) ≠ 0)]
  have hFloor : a ^ Nat.floor w ≤ (n + 1 : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le ha (zero_lt_one.trans_le hRatio), ← hw]
    exact Nat.floor_le (hw.symm ▸ Real.logb_nonneg ha hRatio)
  have hCeil : (n : ℝ) ≤ a ^ Nat.ceil v := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow ha (zero_lt_one.trans_le hnReal), ← hv]
    exact Nat.le_ceil _
  constructor
  · have hBound : (↑(Nat.iterate (maximumNimH k) (Nat.floor w) (k - 1)) : ℝ) ≤ n * d := calc
      _ ≤ a ^ Nat.floor w * (d + d) - d := (envelope _).2
      _ ≤ ((n + 1 : ℝ) / 2) * (d + d) - d :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hFloor (add_nonneg hd.le hd.le)) d
      _ = n * d := by ring
    rw [← hdCast] at hBound
    exact_mod_cast hBound
  · have hBound := (mul_le_mul_of_nonneg_right hCeil hd.le).trans (envelope _).1
    rw [← hdCast] at hBound
    exact_mod_cast hBound

end MetaMathlibExt
