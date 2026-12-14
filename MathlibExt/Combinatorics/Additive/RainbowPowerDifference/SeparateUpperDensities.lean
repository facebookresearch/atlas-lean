/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Separate color densities do not force a rainbow power difference -/

namespace MetaMathlibExt.RainbowPowerDifferenceCounterexample
open Finset

/-- Odds are red. Evens alternate between blue and green on blocks [4^j, 4^(j+1)). -/
private def color (n : ℕ) : Fin 3 :=
  if n % 2 = 1 then 0 else if Nat.log 4 n % 2 = 0 then 1 else 2

private lemma red_iff (n : ℕ) : color n = 0 ↔ n % 2 = 1 := by
  unfold color; split_ifs <;> simp_all

-- In [4A,16A), A=4^j, the six A even positions and six A odd positions have their
-- prescribed colors. We may count within [1,16A] without making any assumption at 16A.
private lemma block (j t : ℕ) (ht : t ≤ 1) :
    let A := 4 ^ j
    let e : Fin 3 := if t = 1 then 0 else if (j + 1) % 2 = 0 then 1 else 2
    6 * A ≤ ((Icc 1 (16 * A)).filter fun x => color x = e).card := by
  intro A e
  have pos : 0 < A := pow_pos (by decide) _
  have bound := card_le_card_of_injOn (s := range (6 * A))
    (t := (Icc 1 (16 * A)).filter fun x => color x = e)
    (fun u => 4 * A + 2 * u + t) (by
      intro u hu
      have hu' := mem_range.mp hu
      have low : 4 ^ (j + 1) ≤ 4 * A + 2 * u + t := by rw [pow_succ']; omega
      have high : 4 * A + 2 * u + t < 4 ^ (j + 1 + 1) := by simp only [pow_succ']; omega
      have logEq := Nat.log_eq_of_pow_le_of_lt_pow low high
      have parity : (4 * A + 2 * u + t) % 2 = t := by omega
      change 4 * A + 2 * u + t ∈ (Icc 1 (16 * A)).filter _
      have bounds : 1 ≤ 4 * A + 2 * u + t ∧ 4 * A + 2 * u + t ≤ 16 * A := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr bounds, by simp only [color, parity, logEq, e]⟩)
    (by intro u _ v _ eq; dsimp only at eq; omega)
  simpa only [card_range] using bound

private lemma frequent (i : Fin 3) (N₀ : ℕ) : ∃ N : ℕ, N₀ ≤ N ∧
    (1 / 4 : ℝ) + 1 / 16 < (((Icc 1 N).filter fun x => color x = i).card : ℝ) / N := by
  let j := 2 * N₀ + if i = 1 then 1 else 0
  let t := if i = 0 then 1 else 0
  let A := 4 ^ j
  have b := block j t (by dsimp [t]; split <;> decide)
  have shade : (if t = 1 then 0 else if (j + 1) % 2 = 0 then 1 else 2 : Fin 3) = i := by
    fin_cases i <;> simp [t, j]; omega
  change 6 * A ≤ ((Icc 1 (16 * A)).filter fun x => color x = _).card at b
  rw [shade] at b
  have ja : j < A := Nat.lt_pow_self (by decide : 1 < 4)
  refine ⟨16 * A, by dsimp [j] at ja; split at ja <;> omega, ?_⟩
  have pos : 0 < A := pow_pos (by decide) _
  rw [lt_div_iff₀ (by positivity)]
  have bound : (6 : ℝ) * A ≤ ((Icc 1 (16 * A)).filter fun x => color x = i).card := by
    exact_mod_cast b
  push_cast; linarith [show (0 : ℝ) < A by exact_mod_cast pos]

private lemma no_rainbow (x y z : ℕ) (h : x = y + z ^ 2) :
    ¬ (color x ≠ color y ∧ color y ≠ color z ∧ color x ≠ color z) := by
  have parity : x % 2 = (y % 2 + (z % 2) ^ 2) % 2 := by simp [h, Nat.add_mod, Nat.pow_mod]
  have zp := Nat.mod_lt z (by decide : 0 < 2)
  have yp := Nat.mod_lt y (by decide : 0 < 2)
  by_cases zo : z % 2 = 1
  · rw [zo] at parity
    have zr := (red_iff z).mpr zo
    by_cases yo : y % 2 = 1
    · exact fun h => h.2.1 ((red_iff y).2 yo |>.trans zr.symm)
    · have xo : x % 2 = 1 := by norm_num at parity; omega
      exact fun h => h.2.2 ((red_iff x).2 xo |>.trans zr.symm)
  · have ze : z % 2 = 0 := by omega
    simp only [ze, zero_pow (by decide : 2 ≠ 0), add_zero, Nat.mod_mod] at parity
    by_cases yo : y % 2 = 1
    · exact fun h => h.1 (((red_iff x).2 (parity.trans yo)).trans ((red_iff y).2 yo).symm)
    · have a := (red_iff y).not.mpr yo; have b := (red_iff z).not.mpr zo
      have c := (red_iff x).not.mpr (by omega)
      intro h; obtain ⟨xy, yz, xz⟩ := h; omega

/-- **Separate upper densities do not force a rainbow solution.** It is false that, for every
integer $k\ge2$ and every three-coloring of the positive integers, upper density greater than
$(4^s-1)/(3\cdot4^s)$ in each color class, with $s=\lfloor k/2\rfloor$, guarantees positive
integers $x,y,z$ of distinct colors satisfying $x=y+z^k$. Here the upper density of each color
class is taken separately: its witnessing prefixes need not be shared with the other colors.

Source: derived here. The assertion refuted is the printed separate-density version of
Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
Rainbow Numbers for $x-y=z^k$*, INTEGERS 24 (2024), A105,
[Theorem 3, p. 9](https://math.colgate.edu/~integers/y105/y105.pdf#page=9). -/
public theorem not_exists_rainbow_powDiff_of_upperDensity :
    ¬ (∀ (k : ℕ) (_hk : 2 ≤ k) (c : ℕ → Fin 3)
      (_hdens : ∀ i : Fin 3, ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
        ((4 : ℝ) ^ (k / 2) - 1) / (3 * 4 ^ (k / 2)) + ε <
          (((Finset.Icc 1 N).filter fun x => c x = i).card : ℝ) / N),
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y + z ^ k ∧
        c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := by
  intro H
  obtain ⟨x, y, z, _, _, _, eq, rain⟩ := H 2 (by decide) color (fun i =>
    ⟨1 / 16, by norm_num, fun N₀ => by
      have h := frequent i N₀
      norm_num at h ⊢
      exact h⟩)
  exact no_rainbow x y z eq rain


end MetaMathlibExt.RainbowPowerDifferenceCounterexample
