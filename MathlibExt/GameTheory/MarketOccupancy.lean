/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Equilibrium occupancies under equal sharing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MarketOccupancy

open Finset

/-- **Potential contribution of one city.** A city of value $v≥0$ with $n$ teams divides
its value equally among them. Add the payoffs earned by successive arrivals when the city
fills from zero to $n$; the empty city's contribution is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.18, p. 97, asks about the harmonic
potential in the market-sharing game. The finite sum is used here as a potential contribution. -/
def cumulative (v : ℝ) (n : ℕ) := ∑ k ∈ range n, v / ((k : ℝ) + 1)

private theorem supporting (v t : ℝ) (hv : 0 ≤ v) (n m : ℕ)
    (enter : v / ((n : ℝ) + 1) ≤ t) (last : 0 < n → t ≤ v / n) :
    cumulative v m ≤ cumulative v n + t * ((m : ℝ) - n) := by
  have step (k : ℕ) : cumulative v (k + 1) = cumulative v k + v / ((k : ℝ) + 1) := sum_range_succ ..
  rcases le_total n m with le|le
  · induction m, le using Nat.le_induction with
    | base => simp
    | succ k nk ih =>
      have den : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ nk
      have a := div_le_div_of_nonneg_left hv (by positivity : 0 < (n : ℝ) + 1) den
      rw [step, Nat.cast_succ]; linarith
  · by_cases eq : n=0
    · have := Nat.eq_zero_of_le_zero (eq ▸ le : m ≤ 0); subst m; simp [eq]
    · have pay := last (Nat.pos_of_ne_zero eq)
      have grow (k : ℕ) (mk : m ≤ k) (kn : k ≤ n) :
          cumulative v m + t * ((k : ℝ) - m) ≤ cumulative v k := by
        induction k, mk using Nat.le_induction with
        | base => simp
        | succ k mk ih =>
          have den : (k : ℝ) + 1 ≤ n := by exact_mod_cast kn
          have a := div_le_div_of_nonneg_left hv (by positivity : 0 < (k : ℝ) + 1) den
          rw [step, Nat.cast_succ]; linarith [ih (by omega)]
      linarith [grow n le (by rfl)]

/-- **One threshold describes all stable counts.** In a nonempty finite collection of cities
with nonnegative values and natural occupancies, no team has a profitable one-team move if
and only if some real $t$ bounds every next arrival's share above and every occupied city's
current share below: next shares are at most $t$, current shares at least $t$. The comparison
against entering one's own city is redundant because its shares decrease with occupancy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.3.1, p. 158, gives potential-game
existence. The common threshold criterion, including ties and empty cities, is proved here. -/
theorem threshold {I : Type*} [Finite I] [Nonempty I] (v : I → ℝ) (n : I → ℕ) :
    (∀ i j, 0 < n i → v j / ((n j : ℝ) + 1) ≤ v i / n i) ↔
      ∃ t : ℝ, (∀ j, v j / ((n j : ℝ) + 1) ≤ t) ∧ ∀ i, 0 < n i → t ≤ v i / n i := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro h
    obtain ⟨j, _, best⟩ := exists_max_image univ (fun i => v i / ((n i : ℝ) + 1)) univ_nonempty
    exact ⟨_, fun i => best i (mem_univ i), fun i hi => h i j hi⟩
  · rintro ⟨t, enter, stay⟩ i j h; exact (enter j).trans (stay i h)

/-- **Every equilibrium globally maximizes the harmonic potential.** For a nonempty finite
set of cities with real nonnegative values, take natural occupancy counts at which no team
can increase its share by moving alone. Any simultaneous reassignment of the same number of
teams has no larger harmonic potential. More generally, altering the total number by $d$
raises the potential by at most $td$, with one price $t$ working for every alternative.
The objective is the harmonic potential, not the sum of the cities' covered values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.3.1, p. 158, gives an exact potential
and pure equilibrium existence. Global maximization and the bound for changes in population
are proved here. -/
theorem global_max {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) (n : I → ℕ)
    (hv : ∀ i, 0 ≤ v i) (stable : ∀ i j, 0 < n i → v j / ((n j : ℝ) + 1) ≤ v i / n i) :
    ∃ t : ℝ, (∀ m : I → ℕ, (∑ i, cumulative (v i) (m i)) ≤ (∑ i, cumulative (v i) (n i)) +
      t * ((∑ i, (m i : ℝ)) - (∑ i, (n i : ℝ)))) ∧
      ∀ m : I → ℕ, (∑ i, m i) = ∑ i, n i →
        (∑ i, cumulative (v i) (m i)) ≤ ∑ i, cumulative (v i) (n i) := by
  obtain ⟨t, enter, stay⟩ := (threshold v n).1 stable
  have bound (m : I → ℕ) := sum_le_sum (s := univ) (fun i _ =>
    supporting (v i) t (hv i) (n i) (m i) (enter i) (stay i))
  simp_rw [sum_add_distrib,← mul_sum, sum_sub_distrib] at bound
  refine ⟨t, bound, ?_⟩; intro m same
  have e : (∑ i, (m i : ℝ)) = ∑ i, (n i : ℝ) := by exact_mod_cast same
  simpa [e] using bound m

end MathlibExt.GameTheory.MarketOccupancy
