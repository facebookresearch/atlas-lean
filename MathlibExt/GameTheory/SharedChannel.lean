/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.SharedChannel

open Finset

variable {k : ℕ}

/-- **Shared channel with a capacity cutoff.** Each of $k$ users chooses a rate in $[0,1]$.
At aggregate rate $s$, a user's payoff is their own rate times the unused fraction
$\max(0,1-s)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §4.5, Example 4.5.1, p. 90. -/
noncomputable def game (k : ℕ) : StrategicGame (Fin k) (fun _ => unitInterval) where
  payoff i x := (x i : ℝ) * max 0 (1 - ∑ j, (x j : ℝ))
  strategy_nonempty _ := ⟨0⟩

private abbrev load (x : Fin k → unitInterval) := ∑ j, (x j : ℝ)
private abbrev others (x : Fin k → unitInterval) (i : Fin k) := ∑ j ∈ univ.erase i, (x j : ℝ)

private theorem split_load (x : Fin k → unitInterval) (i : Fin k) :
    (x i : ℝ) + others x i = load x := add_sum_erase univ (fun j => (x j : ℝ)) (mem_univ i)

private theorem update_pay (x : Fin k → unitInterval) (i : Fin k) (z : unitInterval) :
    (game k).payoff i (Function.update x i z) = (z : ℝ) * max 0 (1 - (z + others x i)) := by
  change ((Function.update x i z) i : ℝ) * max 0 (1 - load (Function.update x i z)) = _
  rw [← split_load _ i, Function.update_self]
  have h : others (Function.update x i z) i = others x i := by
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h]

private theorem best {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) {a : unitInterval} :
    (∀ z : unitInterval, (z : ℝ) * max 0 (1 - (z + y)) ≤ (a : ℝ) * max 0 (1 - (a + y))) ↔
      (a : ℝ) = (1 - y) / 2 := by
  let t : unitInterval := ⟨(1-y)/2, by constructor <;> linarith⟩
  have hpos : 0 < (1-y)/2 := by linarith
  constructor
  · intro h
    have hh := h t
    change (1-y)/2 * max 0 (1 - ((1-y)/2 + y)) ≤ _ at hh
    rw [max_eq_right (by linarith)] at hh
    by_cases ha : 0 ≤ 1 - ((a : ℝ) + y)
    · rw [max_eq_right ha] at hh
      nlinarith [sq_nonneg ((a : ℝ) - (1-y)/2)]
    · rw [max_eq_left (le_of_not_ge ha), mul_zero] at hh
      nlinarith [sq_pos_of_pos hpos]
  · intro ha z; rw [ha, max_eq_right (by linarith : 0 ≤ 1 - ((1-y)/2 + y))]
    by_cases hz : 0 ≤ 1 - ((z : ℝ) + y)
    · rw [max_eq_right hz]; nlinarith [sq_nonneg ((z : ℝ) - (1-y)/2)]
    · rw [max_eq_left (le_of_not_ge hz), mul_zero]; nlinarith [sq_nonneg ((1-y)/2)]

/-- **All pure equilibria of the shared channel.** Either every user sends the rate
$1/(k+1)$, or each user's competitors already fill the channel without that user.
In the latter case each user's payoff is zero for every unilateral deviation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §4.5, Example 4.5.1, p. 90, for the positive-throughput
profile; the characterization including all saturated equilibria is proved here. -/
theorem isNash_iff (x : Fin k → unitInterval) : (game k).IsNash x ↔
    (∀ i, (x i : ℝ) = 1 / (k + 1 : ℝ)) ∨ (∀ i, 1 ≤ ∑ j ∈ univ.erase i, (x j : ℝ)) := by
  have nonneg (i : Fin k) : 0 ≤ others x i := sum_nonneg fun j _ => (x j).2.1
  have iff' : (game k).IsNash x ↔ ∀ i (z : unitInterval),
      (z : ℝ) * max 0 (1 - (z + others x i)) ≤ (x i : ℝ) * max 0 (1 - (x i + others x i)) := by
    simp only [StrategicGame.IsNash, StrategicGame.IsBestResponse, update_pay]
  rw [iff']; constructor
  · intro h; by_cases hall : ∀ i, 1 ≤ others x i
    · exact Or.inr hall
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hxi := (best (nonneg i) (lt_of_not_ge hi)).1 (h i)
      have hload : load x < 1 := by rw [← split_load x i, hxi]; linarith
      have same (j : Fin k) : (x j : ℝ) = 1 - load x := by
        have hs := split_load x j
        have hlt : others x j < 1 := by linarith [(x j).2.1]
        have := (best (nonneg j) hlt).1 (h j); linarith
      have eq : load x = (k : ℝ) * (1-load x) := by
        calc load x = ∑ _ : Fin k, (1-load x) := sum_congr rfl fun j _ => same j
             _ = _ := by simp; ring
      refine Or.inl fun j => ?_
      rw [same]; apply (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).2; linarith
  · rintro (hu | hs) i z
    · have ht : load x = k * (1/((k:ℝ)+1)) := by
        calc load x = ∑ _ : Fin k, (1/((k:ℝ)+1)) := sum_congr rfl fun j _ => hu j
             _ = _ := by simp
      have rel := split_load x i; rw [ht, hu] at rel
      have heq : (k:ℝ) * (1/((k:ℝ)+1)) + 1/((k:ℝ)+1) = 1 := by field_simp
      have hp : 0 < 1/((k:ℝ)+1) := by positivity
      exact (best (nonneg i) (by linarith)).2 (by rw [hu]; linarith) z
    · have h1 : 1 - ((z : ℝ) + others x i) ≤ 0 := by linarith [hs i, z.2.1]
      have h2 : 1 - ((x i : ℝ) + others x i) ≤ 0 := by linarith [hs i, (x i).2.1]
      rw [max_eq_left h1, max_eq_left h2, mul_zero, mul_zero]

/-- **Positive throughput and the welfare comparison.** In the symmetric positive-throughput
profile each user receives $1/(k+1)^2$. With $k>1$, splitting half the channel equally yields
$1/(4k)$ to each, strictly more than at that equilibrium. The improved profile is not Nash.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §4.5, Example 4.5.1, p. 90, gives the two symmetric rates
and their payoffs and describes half-capacity sharing as non-equilibrium. The strict comparison
and non-equilibrium statement here are restricted to $k>1$. -/
theorem equal_sharing_comparison (hk : 1 < k) (x y : Fin k → unitInterval)
    (hx : ∀ i, (x i : ℝ) = 1 / (k + 1 : ℝ)) (hy : ∀ i, (y i : ℝ) = 1 / (2 * (k : ℝ))) :
    (game k).IsNash x ∧ ¬(game k).IsNash y ∧ ∀ i,
      (game k).payoff i x = 1 / (k + 1 : ℝ)^2 ∧ (game k).payoff i y = 1 / (4 * (k : ℝ)) ∧
      (game k).payoff i x < (game k).payoff i y := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hpos : (0:ℝ) < k := by linarith
  have sx : load x = (k:ℝ) / (k+1) := by simp [load, hx, div_eq_mul_inv]
  have sy : load y = 1/2 := by simp [load, hy, div_eq_mul_inv, ne_of_gt hpos, mul_comm]
  have spare : 1 - load x = 1 / (k+1 : ℝ) := by rw [sx]; field_simp; ring
  have hfree : 0 ≤ 1 - load x := spare ▸ by positivity
  refine ⟨(isNash_iff _).2 (Or.inl hx), ?_, ?_⟩
  · let i : Fin k := ⟨0, by omega⟩
    rintro h; rcases (isNash_iff y).1 h with hu | hz
    · have he := hu i; rw [hy] at he
      have hprod : (2*(k:ℝ)) = k+1 := by simpa only [one_div, inv_inj] using he
      linarith
    · have he := hz i; have hs := split_load y i; rw [sy] at hs; linarith [(y i).2.1]
  · intro i
    have px : (game k).payoff i x = 1 / (k+1 : ℝ)^2 := by
      change (x i : ℝ) * max 0 (1 - load x) = _
      rw [hx, max_eq_right hfree, spare, one_div_mul_one_div, sq]
    have py : (game k).payoff i y = 1 / (4*(k:ℝ)) := by
      change (y i : ℝ) * max 0 (1 - load y) = _; rw [hy, sy]; norm_num; ring
    refine ⟨px, py, ?_⟩; rw [px, py]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_pos_of_pos (sub_pos.mpr hk')]

end MathlibExt.GameTheory.SharedChannel
