/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Last-place opposition under strict plurality victory -/

@[expose] public section
namespace MathlibExt.GameTheory.PluralityLastPlace

open Finset

private theorem fill (m cap u : ℕ) (bound : u ≤ m * cap) :
    ∃ x : Fin m → ℕ, (∑ i, x i)=u ∧ ∀ i, x i ≤ cap := by
  induction m generalizing u with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero] at bound; subst u; exact ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    let a := min u cap
    have h : u - a ≤ m * cap := by dsimp [a]; rw [Nat.succ_mul] at bound; omega
    obtain ⟨x, sx, hx⟩ := ih _ h
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]; simp [sx, a]
    · exact Fin.cases (min_le_right ..) hx

/-- **Fewest first-place ballots for a sole plurality winner.** With $N≥1$ voters and $m≥1$
opponents, a candidate can win outright with $t$ first places exactly when $1≤t≤N$ and the
remaining votes fit in $m$ piles of at most $t-1$. The minimum attainable $t$ is the integer
quotient $\lfloor(N+2m)/(m+1)\rfloor$. Every nonnegative count vector here is an actual
first-place tally: extend each chosen first place with any order of the remaining candidates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1 and Figure 13.2, pp. 216–217, show
a plurality winner need not have a majority. The exact finite threshold is proved here. -/
theorem minimum_firsts (N m : ℕ) (hn : 0 < N) (hm : 0 < m) :
    let W := fun t => ∃ x : Fin m → ℕ, t + (∑ i, x i)=N ∧ ∀ i, x i<t
    (∀ t, W t ↔ 0 < t ∧ t ≤ N ∧ N - t ≤ m * (t - 1)) ∧
      IsLeast {t | W t} ((N + 2 * m) / (m + 1)) := by
  intro W
  have iffW (t : ℕ) : W t ↔ 0 < t ∧ t ≤ N ∧ N - t ≤ m * (t - 1) := by
    constructor
    · rintro ⟨x, total, small⟩
      have pos := small ⟨0, hm⟩
      have le := sum_le_sum (s := univ) (fun i _ => (show x i ≤ t - 1 by have := small i; omega))
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at le; omega
    · rintro ⟨pos, le, cap⟩; obtain ⟨x, sx, hx⟩ := fill m (t - 1) (N - t) cap
      exact ⟨x, by omega, fun i => by have := hx i; omega⟩
  let L := (N + 2 * m) / (m + 1)
  have lower (k : ℕ) : L ≤ k + 1 ↔ N ≤ k + 1 + m * k := by
    dsimp [L]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; simp only [Nat.add_sub_cancel]
    constructor <;> intro h <;> nlinarith
  have pos : 1 ≤ L := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have within : L ≤ N := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (lower a).2 (by omega)
  refine ⟨iffW,⟨(iffW L).2 ⟨pos, within, ?_⟩, ?_⟩⟩
  · have b := (lower k).1 (by omega); rw [hk]; simp; omega
  · intro t h; obtain ⟨positive, _, bound⟩ := (iffW t).1 h
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    exact (lower a).2 (by simp at bound; omega)

/-- **Most voters who can rank an outright plurality winner last.** In an election with $N>0$
complete strict ballots and $m≥1$ other candidates, write $x_i$ for opponent $i$'s first
places. Those ballots include at most $x_i$ last places for the winner. The maximum number
of last places is $N-\lfloor(N+2m)/(m+1)\rfloor$. At an attaining tally every opposing
first-place ballot puts the winner last; intermediate candidates can be ordered arbitrarily.
The construction is valid even with only one opponent, when there are no intermediate ranks.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.1 and Figure 13.2, pp. 216–217,
exhibit majority opposition at the bottom rank. The sharp cap is proved here. -/
theorem maximum_lasts (N m : ℕ) (hn : 0 < N) (hm : 0 < m) :
    let L := (N + 2 * m) / (m + 1)
    (∀ (t : ℕ) (x y : Fin m → ℕ), t + (∑ i, x i)=N → (∀ i, x i<t) → (∀ i, y i ≤ x i) →
      (∑ i, y i) ≤ N - L) ∧
      ∃ x : Fin m → ℕ, L + (∑ i, x i)=N ∧ (∀ i, x i<L) ∧ (∑ i, x i)=N - L := by
  intro L; have theoremW := (minimum_firsts N m hn hm).2
  constructor
  · intro t x y tot strict le; have low := theoremW.2 ⟨x, tot, strict⟩
    change L ≤ t at low; have sumY := sum_le_sum (s := univ) (fun i _ => le i); omega
  · obtain ⟨x, total, less⟩ := theoremW.1; change L + (∑ i, x i)=N at total
    exact ⟨x, total, less, by omega⟩

end MathlibExt.GameTheory.PluralityLastPlace
