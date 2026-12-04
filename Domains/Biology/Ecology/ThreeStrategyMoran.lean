/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.BirthDeathComparison
public import Domains.Biology.PopulationGenetics.Moran
public import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixation probabilities of the Moran process with three strategies

A population of `N` individuals of three types A, B and C (`0`, `1` and `2`) is in the state
`x = (i, j, N - i - j)` (`State N`) when it has `i` individuals of type A, `j` of type B and
`N - i - j` of type C; these are the points `(i, j)` of the triangular mesh
`Λ_N = {(i, j) : i + j ≤ N}`. Given fitness functions `φ` (`φ t x` is the fitness of type `t` at
the counts `x`), one step of the Moran process chooses an individual to reproduce with probability
proportional to its fitness and, independently, an individual to die uniformly; the offspring,
of its parent's type, replaces it. An offspring of type `k` replaces an individual of type `l`
with the weight `p^{kl}(x) = (x_k φ_k / S)(x_l / N)`, `S = ∑_t x_t φ_t` (`replaceProb`), and
`transition φ N` is the resulting matrix on the states, in which the monomorphic states absorb.
When the fitnesses are positive for every type present in a mixed state (`PositiveFitness φ N`)
and `N ≠ 0`, it is a stochastic matrix, `fixationProb φ N t x` is the probability that type `t`
fixes from `x` (`α`, `β` and `γ` for `t = 0, 1, 2`), and `upProb φ N t x` and `downProb φ N t x`
are the probabilities `Z⁺` and `Z⁻` that one step raises or lowers the number of individuals of
type `t`. The pay-off fitnesses
`payoffFitness M w N` are the frequency-dependent fitnesses of Ferreira and Neves's (16). The
results for general fitness functions assume only `PositiveFitness φ N`, which pay-off fitnesses
with positive pay-offs and `0 ≤ w ≤ 1` satisfy (`positiveFitness_payoff`).

The comparison with a birth–death chain uses no coupling: under the conditions on `Z⁺` and `Z⁻`,
the birth–death fixation probability, as a function of the count of type `t`, is subharmonic (or
superharmonic) for the three-strategy chain, and the maximum principle
(`BirthDeathChain.fixationProb_comp_le_of_comparison`) compares it with `fixationProb`. So the
bounds need neither the no-crossing conditions (29) and (33) of Ferreira and Neves's coupling
proof nor, for the comparison chains of extreme `Z⁺` and `Z⁻`, a large population.

## Main definitions

* `State`, `replaceProb`, `transition`: the states, the replacement probabilities and the
  transition matrix.
* `fixationProb`, `upProb`, `downProb`: the fixation probabilities and the probabilities `Z⁺`, `Z⁻`.
* `PositiveFitness`, `payoffFitness`: positive fitnesses, and the pay-off fitnesses (16).
* `IsMeshInterior`: the interior points of a set of states.
* `lowUp`, `lowDown`, `highUp`, `highDown`: the comparison chains `min Z⁺`, `max Z⁻`, `max Z⁺`
  and `min Z⁻` over the states with a given count.

## Main results

The results of the first eight items assume `PositiveFitness φ N`:

* `transition_mem_rowStochastic`: `transition φ N` is a stochastic matrix.
* `existsUnique_fixationProb`: for `N ≠ 0`, the first-step equations with the boundary values `1`
  at the monomorphic state of type `t` and `0` where `t` is absent have the unique solution
  `fixationProb φ N t`.
* `exists_border_le`: the maximum principle: a function that solves the first-step equations at
  the interior points of a set `R` of states is, at each point of `R`, at most its value at some
  border point of `R`.
* `sum_fixationProb`: for `N ≠ 0`, the three fixation probabilities add up to `1`.
* `fixationProb_eq_of_edge`: for `N ≠ 0`, on an edge of the triangle, `fixationProb` is the
  fixation probability of a two-strategy Moran process.
* `bdFixationProb_le_fixationProb`, `fixationProb_le_bdFixationProb`: for `N ≠ 0`, the coupling
  bounds by a birth–death chain whose up- and down-step probabilities bound `Z⁺` and `Z⁻`.
* `upProb_le_upProb_iff`: the extremizing states of `Z⁺` and `Z⁻` coincide.
* `comparison_bounds`: the bounds by the comparison chains `lowUp`, `lowDown` and `highUp`,
  `highDown`, for every `N ≥ 1`.
* `moranFixation_le_fixationProb_const`, `fixationProb_le_moranFixation_const`,
  `fixationProb_bounds_const`: for `N ≠ 0`, the bounds for frequency-independent fitnesses
  (positive constants in the first two, `f > g > h > 0` in the third).
* `tendsto_fixationProb_const`: for constant fitnesses `f > g > h > 0`, the fittest type fixes
  with probability tending to `1` along states whose fraction of A individuals tends to `a > 0`.
* `positiveFitness_payoff`: pay-off fitnesses with positive pay-offs and `0 ≤ w ≤ 1` are positive.
* `fixationProb_coupling_bounds`: the statements above for the pay-off fitnesses (16) with
  positive pay-offs and `0 ≤ w ≤ 1`, the constant-fitness ones when these fitnesses are
  constants.

## References

* E. M. Ferreira and A. G. M. Neves, *Fixation probabilities for the Moran process with three or
  more strategies: general and coupling results*, J. Math. Biol. 81 (2020), 277–314,
  arXiv:1811.09552, Sections 2.3 and 3.
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.ThreeStrategyMoran

open MathlibExt.Probability MathlibExt.Biology.PopulationGenetics

/-- **States of the three-strategy Moran process.** For a population of `N` individuals of the
types `0`, `1` and `2` (A, B and C), the count vectors `x : Fin 3 → ℕ` with
`x 0 + x 1 + x 2 = N`: the state `(i, j)` of `Λ_N = {(i, j) : i + j ≤ N}`, with `i` individuals
of type A, `j` of type B and `N - i - j` of type C, is `x = (i, j, N - i - j)`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.3, the state space `Λ_N`. -/
abbrev State (N : ℕ) := {x : Fin 3 → ℕ // ∑ k, x k = N}

instance (N : ℕ) : Fintype (State N) :=
  Fintype.subtype (univ.piAntidiag N) fun x => by simp [mem_piAntidiag]

variable (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ)

-- The total fitness `S(x) = ∑ₖ xₖ φₖ(x)` of the population with count vector `x`.
noncomputable def totalFitness (x : Fin 3 → ℕ) : ℝ := ∑ k, (x k : ℝ) * φ k x

/-- **Replacement probabilities of the three-strategy Moran process.** For fitness functions `φ`
(`φ k x` is the fitness of an individual of type `k` when the counts are `x`) and a population of
size `N`, the weight `p^{kl}(x) = (xₖ φₖ(x) / S(x)) (x_l / N)`, with `S(x) = ∑ₘ xₘ φₘ(x)`, of
choosing an individual of type `k` to reproduce (with probability proportional to its fitness)
and, independently and uniformly, an individual of type `l` to die. Lean's division gives `0` when
`S(x) = 0` or `N = 0`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(17)–(19). -/
noncomputable def replaceProb (x : Fin 3 → ℕ) (k l : Fin 3) : ℝ :=
  (x k : ℝ) * φ k x / totalFitness φ x * ((x l : ℝ) / N)

-- The counts after an offspring of type `k` replaces an individual of type `l`.
def replace (x : Fin 3 → ℕ) (k l : Fin 3) : Fin 3 → ℕ :=
  x + Pi.single k 1 - Pi.single l 1

-- The state after an offspring of type `k` replaces an individual of type `l`, when that is a
-- state (it is when `k = l` or `x l ≠ 0`), and the state `x` itself otherwise.
def moveTo {N : ℕ} (x : State N) (k l : Fin 3) : State N :=
  if h : ∑ m, replace x k l m = N then ⟨replace x k l, h⟩ else x

-- The probability `∑_{k ≠ l} p^{kl}(x)` that one step changes the counts.
noncomputable def moveProb (x : Fin 3 → ℕ) : ℝ :=
  ∑ k, ∑ l ∈ univ.erase k, replaceProb φ N x k l

/-- **Transition matrix of the three-strategy Moran process.** On the states `State N`, the step
in which an offspring of type `k` replaces an individual of type `l ≠ k` has the weight
`replaceProb φ N x k l`, and the counts stay as they are with the remaining weight
`1 - ∑_{k ≠ l} replaceProb φ N x k l`; when `PositiveFitness φ N` holds, this is a stochastic
matrix (`transition_mem_rowStochastic`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(18)–(20). -/
noncomputable def transition : Matrix (State N) (State N) ℝ := fun x y =>
  (if y = x then 1 - moveProb φ N x else 0) +
    ∑ k, ∑ l ∈ univ.erase k, if (y : Fin 3 → ℕ) = replace x k l then replaceProb φ N x k l else 0

-- Monomorphic states of the three-strategy Moran process. The state `vertex N k` in which
-- all `N` individuals have type `k`.
def vertex (k : Fin 3) : State N := ⟨Pi.single k N, by simp⟩

/-- **Fixation probabilities of the three-strategy Moran process.** The limit as `n → ∞` of the
entry `Pⁿ(x, vertex N k)` of the `n`-th power of `P = transition φ N`, at the monomorphic state
`vertex N k` of type `k`, as a limit of Lean's `limUnder` (which takes a junk value when the limit
does not exist). When `PositiveFitness φ N` holds, `P` is a stochastic matrix in which
`vertex N k` absorbs, `Pⁿ(x, vertex N k)` is the probability that type `k` has fixed by step `n`,
and the limit exists (`fixationProb_tendsto`): `fixationProb φ N k x` is then the probability that
type `k` fixes, starting from `x` (`α`, `β` and `γ` for `k = 0, 1, 2`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.3 (`α_{ij}`, `β_{ij}`, `γ_{ij}`). -/
noncomputable def fixationProb (k : Fin 3) (x : State N) : ℝ :=
  limUnder atTop fun n => (transition φ N ^ n) x (vertex N k)

/-- **Up-step probability in the three-strategy Moran process.**
`upProb φ N k x = ∑_{l ≠ k} p^{kl}(x)`, the total weight of the steps from the counts `x` that raise
the number of individuals of type `k`; for `k = 0` it is `Z⁺ = p^{AB} + p^{AC}`. When
`PositiveFitness φ N` holds and `x` is a state, it is the probability that one step raises that
number (`sum_filter_transition_up`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(27). -/
noncomputable def upProb (k : Fin 3) (x : Fin 3 → ℕ) : ℝ :=
  ∑ l ∈ univ.erase k, replaceProb φ N x k l

/-- **Down-step probability in the three-strategy Moran process.**
`downProb φ N k x = ∑_{l ≠ k} p^{lk}(x)`, the total weight of the steps from the counts `x` that
lower the number of individuals of type `k`; for `k = 0` it is `Z⁻ = p^{BA} + p^{CA}`. When
`PositiveFitness φ N` holds and `x` is a state, it is the probability that one step lowers that
number (`sum_filter_transition_down`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(27). -/
noncomputable def downProb (k : Fin 3) (x : Fin 3 → ℕ) : ℝ :=
  ∑ l ∈ univ.erase k, replaceProb φ N x l k

/-- **Positive fitnesses of a three-strategy Moran process.** The fitness functions `φ` are positive
for every type present in a state of `N` individuals in which at least two types are present.

Source: derived here; the pay-off fitnesses (16) of Ferreira and Neves satisfy it
(`positiveFitness_payoff`). -/
def PositiveFitness : Prop :=
  ∀ x : State N, ∀ k l : Fin 3, k ≠ l → 0 < x.1 k → 0 < x.1 l → 0 < φ k x

variable {φ N}

/-! ### Moves -/

theorem replace_apply (x : Fin 3 → ℕ) (k l m : Fin 3) :
    replace x k l m = x m + (if m = k then 1 else 0) - (if m = l then 1 else 0) := by
  simp [replace, Pi.single_apply]

theorem replace_self (x : Fin 3 → ℕ) (k : Fin 3) : replace x k k = x := by
  funext m
  rw [replace_apply]
  split_ifs <;> omega

theorem replace_apply_left (x : Fin 3 → ℕ) {k l : Fin 3} (hkl : k ≠ l) :
    replace x k l k = x k + 1 := by
  rw [replace_apply]
  simp [hkl]

theorem replace_apply_right (x : Fin 3 → ℕ) {k l : Fin 3} (hkl : k ≠ l) :
    replace x k l l = x l - 1 := by
  rw [replace_apply]
  simp [Ne.symm hkl]

theorem replace_apply_of_ne (x : Fin 3 → ℕ) {k l m : Fin 3} (hmk : m ≠ k) (hml : m ≠ l) :
    replace x k l m = x m := by
  rw [replace_apply]
  simp [hmk, hml]

theorem sum_replace (x : Fin 3 → ℕ) {k l : Fin 3} (hl : 0 < x l) :
    ∑ m, replace x k l m = ∑ m, x m := by
  simp only [Fin.sum_univ_three, replace_apply]
  fin_cases k <;> fin_cases l <;> simp at hl ⊢ <;> omega

theorem replace_ne (x : Fin 3 → ℕ) {k l : Fin 3} (hkl : k ≠ l) : replace x k l ≠ x := by
  intro h
  have := congrFun h k
  rw [replace_apply_left x hkl] at this
  omega

theorem moveTo_val (x : State N) {k l : Fin 3} (hl : 0 < x.1 l) :
    (moveTo x k l : Fin 3 → ℕ) = replace x k l := by
  have h : ∑ m, replace x k l m = N := (sum_replace x.1 hl).trans x.2
  simp [moveTo, h]

theorem replaceProb_eq_zero_of_right (x : Fin 3 → ℕ) (k : Fin 3) {l : Fin 3} (hl : x l = 0) :
    replaceProb φ N x k l = 0 := by
  simp [replaceProb, hl]

theorem replaceProb_eq_zero_of_left (x : Fin 3 → ℕ) {k : Fin 3} (l : Fin 3) (hk : x k = 0) :
    replaceProb φ N x k l = 0 := by
  simp [replaceProb, hk]

theorem apply_le (x : State N) (k : Fin 3) : x.1 k ≤ N :=
  calc x.1 k ≤ ∑ m, x.1 m := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
    _ = N := x.2

/-! ### Sums over states -/

-- Summing a function of the states against the indicator of one count vector.
theorem sum_ite_val_eq (r : Fin 3 → ℕ) (g : State N → ℝ) :
    ∑ y : State N, (if (y : Fin 3 → ℕ) = r then g y else 0) =
      if h : ∑ m, r m = N then g ⟨r, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩ (fun y _ hy => by
      have : (y : Fin 3 → ℕ) ≠ r := fun hyr => hy (Subtype.ext hyr)
      simp [this]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    have : (y : Fin 3 → ℕ) ≠ r := fun hyr => h (hyr ▸ y.2)
    simp [this]

-- One step of the three-strategy Moran process. For every function `u` of the states,
-- `∑_y P(x, y) u(y) = u(x) + ∑_{k ≠ l} p^{kl}(x) (u(x_{k ← l}) - u(x))`, where `x_{k ← l}` is the
-- state after an offspring of type `k` replaces an individual of type `l` and
-- `P = transition φ N`.
theorem sum_transition_mul (x : State N) (u : State N → ℝ) :
    ∑ y, transition φ N x y * u y =
      u x + ∑ k, ∑ l ∈ univ.erase k, replaceProb φ N x k l * (u (moveTo x k l) - u x) := by
  have hterm (k l : Fin 3) : ∑ y : State N, (if (y : Fin 3 → ℕ) = replace x k l then
      replaceProb φ N x k l else 0) * u y = replaceProb φ N x k l * u (moveTo x k l) := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_val_eq]
    by_cases hl : x.1 l = 0
    · simp [replaceProb_eq_zero_of_right _ _ hl]
    · have h : ∑ m, replace x k l m = N := (sum_replace x.1 (Nat.pos_of_ne_zero hl)).trans x.2
      simp [h, moveTo]
  have h2 : ∑ y : State N, (∑ k, ∑ l ∈ univ.erase k, if (y : Fin 3 → ℕ) = replace x k l then
      replaceProb φ N x k l else 0) * u y = ∑ k, ∑ l ∈ univ.erase k, ∑ y : State N,
      (if (y : Fin 3 → ℕ) = replace x k l then replaceProb φ N x k l else 0) * u y := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
  have h1 : ∑ y : State N, (if y = x then 1 - moveProb φ N x else 0) * u y =
      (1 - moveProb φ N x) * u x := by
    simp [ite_mul]
  simp only [transition, add_mul, sum_add_distrib]
  rw [h1, h2]
  simp_rw [hterm]
  simp only [mul_sub, sum_sub_distrib, moveProb, sub_mul, ← sum_mul, one_mul]
  ring

/-! ### The chain is stochastic -/

-- A state is mixed when two types are present.
theorem replaceProb_eq_zero_of_not_mixed {x : Fin 3 → ℕ}
    (hx : ¬ ∃ k l : Fin 3, k ≠ l ∧ 0 < x k ∧ 0 < x l) {k l : Fin 3} (hkl : k ≠ l) :
    replaceProb φ N x k l = 0 := by
  simp only [not_exists, not_and, not_lt] at hx
  rcases Nat.eq_zero_or_pos (x k) with hk | hk
  · exact replaceProb_eq_zero_of_left _ _ hk
  · exact replaceProb_eq_zero_of_right _ _ (Nat.le_zero.mp (hx k l hkl hk))

theorem totalFitness_pos (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3} (hkl : k ≠ l)
    (hk : 0 < x.1 k) (hl : 0 < x.1 l) : 0 < totalFitness φ x := by
  unfold totalFitness
  have hnn : ∀ m ∈ univ, 0 ≤ (x.1 m : ℝ) * φ m x := by
    intro m _
    rcases Nat.eq_zero_or_pos (x.1 m) with h0 | hm
    · simp [h0]
    · have : 0 < φ m x := by
        by_cases hmk : m = k
        · subst hmk; exact hφ x m l hkl hm hl
        · exact hφ x m k hmk hm hk
      positivity
  have hk' : 0 < (x.1 k : ℝ) * φ k x := mul_pos (by exact_mod_cast hk) (hφ x k l hkl hk hl)
  exact lt_of_lt_of_le hk' (single_le_sum hnn (mem_univ k))

theorem replaceProb_pos (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3} (hkl : k ≠ l)
    (hk : 0 < x.1 k) (hl : 0 < x.1 l) : 0 < replaceProb φ N x k l := by
  have hS := totalFitness_pos hφ hkl hk hl
  have hf := hφ x k l hkl hk hl
  have hN : (0 : ℝ) < N := by
    have : x.1 k ≤ N := apply_le x k
    exact_mod_cast hk.trans_le this
  have hk' : (0 : ℝ) < x.1 k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < x.1 l := by exact_mod_cast hl
  unfold replaceProb
  positivity

theorem replaceProb_nonneg (hφ : PositiveFitness φ N) (x : State N) {k l : Fin 3} (hkl : k ≠ l) :
    0 ≤ replaceProb φ N x k l := by
  rcases Nat.eq_zero_or_pos (x.1 k) with hk | hk
  · rw [replaceProb_eq_zero_of_left _ _ hk]
  rcases Nat.eq_zero_or_pos (x.1 l) with hl | hl
  · rw [replaceProb_eq_zero_of_right _ _ hl]
  exact (replaceProb_pos hφ hkl hk hl).le

-- In a mixed state, the replacement probabilities add up to `1`.
theorem sum_sum_replaceProb (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3} (hkl : k ≠ l)
    (hk : 0 < x.1 k) (hl : 0 < x.1 l) : ∑ m, ∑ n, replaceProb φ N x m n = 1 := by
  have hS := (totalFitness_pos hφ hkl hk hl).ne'
  have hN : (N : ℝ) ≠ 0 := by
    have : x.1 k ≤ N := apply_le x k
    exact_mod_cast (hk.trans_le this).ne'
  have hsum : ∑ n, ((x.1 n : ℝ) / N) = 1 := by
    rw [← sum_div, ← Nat.cast_sum, x.2, div_self hN]
  simp only [replaceProb, ← mul_sum, hsum, mul_one, ← sum_div]
  exact div_self hS

theorem moveProb_le_one (hφ : PositiveFitness φ N) (x : State N) : moveProb φ N x ≤ 1 := by
  by_cases hmix : ∃ k l : Fin 3, k ≠ l ∧ 0 < x.1 k ∧ 0 < x.1 l
  · obtain ⟨k, l, hkl, hk, hl⟩ := hmix
    rw [← sum_sum_replaceProb hφ hkl hk hl, moveProb]
    refine sum_le_sum fun m _ => ?_
    rw [← add_sum_erase _ _ (mem_univ m)]
    have : 0 ≤ replaceProb φ N x m m := by
      rcases Nat.eq_zero_or_pos (x.1 m) with h0 | hm
      · rw [replaceProb_eq_zero_of_left _ _ h0]
      · have hS := totalFitness_pos hφ hkl hk hl
        have hfm : 0 < φ m x := by
          by_cases hmk : m = k
          · subst hmk; exact hφ x m l hkl hm hl
          · exact hφ x m k hmk hm hk
        unfold replaceProb
        positivity
    linarith
  · have : moveProb φ N x = 0 := by
      refine sum_eq_zero fun k _ => sum_eq_zero fun l hl => ?_
      exact replaceProb_eq_zero_of_not_mixed hmix (Ne.symm (ne_of_mem_erase hl))
    rw [this]
    exact zero_le_one

/-- **The three-strategy Moran process is a Markov chain.** If the fitness functions `φ` are
positive for every type present in a mixed state of `N` individuals (`PositiveFitness φ N`), then
`transition φ N` is a stochastic matrix.

Source: derived here. -/
theorem transition_mem_rowStochastic (hφ : PositiveFitness φ N) :
    transition φ N ∈ Matrix.rowStochastic ℝ (State N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold transition
    refine add_nonneg ?_ (sum_nonneg fun k _ => sum_nonneg fun l hl => ?_)
    · split_ifs
      · linarith [moveProb_le_one hφ x]
      · exact le_rfl
    · split_ifs
      · exact replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hl))
      · exact le_rfl
  · have := sum_transition_mul (φ := φ) x (fun _ => 1)
    simpa using this

theorem transition_apply_of_ne {x y : State N} (hyx : y ≠ x) :
    transition φ N x y = ∑ k, ∑ l ∈ univ.erase k,
      if (y : Fin 3 → ℕ) = replace x k l then replaceProb φ N x k l else 0 := by
  simp [transition, hyx]

-- A step of positive probability other than staying put is a replacement `k ← l` with `k ≠ l`,
-- with both types present.
theorem exists_of_transition_ne_zero {x y : State N} (h : transition φ N x y ≠ 0) (hyx : y ≠ x) :
    ∃ k l : Fin 3, k ≠ l ∧ 0 < x.1 k ∧ 0 < x.1 l ∧ (y : Fin 3 → ℕ) = replace x k l := by
  rw [transition_apply_of_ne hyx] at h
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, hl, hkl⟩ := exists_ne_zero_of_sum_ne_zero hk
  split_ifs at hkl with hy
  · refine ⟨k, l, Ne.symm (ne_of_mem_erase hl), ?_, ?_, hy⟩
    · exact Nat.pos_of_ne_zero fun h0 => hkl (replaceProb_eq_zero_of_left _ _ h0)
    · exact Nat.pos_of_ne_zero fun h0 => hkl (replaceProb_eq_zero_of_right _ _ h0)
  · exact absurd rfl hkl

-- One step changes each type count by at most one.
theorem transition_skipFree (k : Fin 3) {x y : State N} (h : transition φ N x y ≠ 0) :
    (y : Fin 3 → ℕ) k ≤ x.1 k + 1 ∧ x.1 k ≤ (y : Fin 3 → ℕ) k + 1 := by
  by_cases hyx : y = x
  · subst hyx; omega
  obtain ⟨m, l, -, -, hl, hy⟩ := exists_of_transition_ne_zero h hyx
  rw [hy, replace_apply]
  split_ifs <;> omega

-- A type that is absent stays absent.
theorem transition_absent {k : Fin 3} {x y : State N} (hk : x.1 k = 0)
    (h : transition φ N x y ≠ 0) : (y : Fin 3 → ℕ) k = 0 := by
  by_cases hyx : y = x
  · subst hyx; exact hk
  obtain ⟨m, l, -, hm, -, hy⟩ := exists_of_transition_ne_zero h hyx
  have hmk : k ≠ m := fun h' => by subst h'; omega
  rw [hy, replace_apply]
  split_ifs <;> omega

theorem transition_moveTo_pos (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3}
    (hkl : k ≠ l) (hk : 0 < x.1 k) (hl : 0 < x.1 l) : 0 < transition φ N x (moveTo x k l) := by
  have hval := moveTo_val (k := k) x hl
  have hne : moveTo x k l ≠ x := fun h' => replace_ne x.1 hkl (by rw [← hval, h'])
  rw [transition_apply_of_ne hne]
  have hnn : ∀ m ∈ univ, 0 ≤ ∑ n ∈ univ.erase m, (if ((moveTo x k l : State N) : Fin 3 → ℕ) =
      replace x m n then replaceProb φ N x m n else 0) := fun m _ =>
    sum_nonneg fun n hn => by
      split_ifs
      · exact replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hn))
      · exact le_rfl
  refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ k))
  have hnn' : ∀ n ∈ univ.erase k, 0 ≤ (if ((moveTo x k l : State N) : Fin 3 → ℕ) =
      replace x k n then replaceProb φ N x k n else 0) := fun n hn => by
    split_ifs
    · exact replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hn))
    · exact le_rfl
  refine lt_of_lt_of_le ?_ (single_le_sum hnn' (mem_erase.mpr ⟨Ne.symm hkl, mem_univ l⟩))
  rw [ite_eq_left hval]
  exact replaceProb_pos hφ hkl hk hl

/-! ### Up- and down-steps of a type count -/

-- Up- and down-step probabilities as transition probabilities. The probability under
-- `transition φ N` that one step from `x` raises the count of type `k` by one is
-- `upProb φ N k x`.
theorem sum_filter_transition_up (x : State N) (k : Fin 3) :
    ∑ y : State N with y.1 k = x.1 k + 1, transition φ N x y = upProb φ N k x := by
  rw [sum_filter]
  have := sum_transition_mul (φ := φ) x (fun y => if (y : Fin 3 → ℕ) k = x.1 k + 1 then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  have hx0 : ¬ (x.1 k = x.1 k + 1) := by omega
  simp only [hx0, ite_false, zero_add, sub_zero]
  rw [upProb, Fintype.sum_eq_single k]
  · refine sum_congr rfl fun l hl => ?_
    have hlk : l ≠ k := ne_of_mem_erase hl
    by_cases hx : x.1 l = 0
    · simp [replaceProb_eq_zero_of_right _ _ hx]
    · rw [moveTo_val x (Nat.pos_of_ne_zero hx), replace_apply_left _ (Ne.symm hlk)]
      simp
  · intro m hm
    refine sum_eq_zero fun l hl => ?_
    by_cases hx : x.1 l = 0
    · simp [replaceProb_eq_zero_of_right _ _ hx]
    · rw [moveTo_val x (Nat.pos_of_ne_zero hx)]
      have : replace x m l k ≠ x.1 k + 1 := by
        rw [replace_apply]
        split_ifs <;> omega
      simp [this]

-- Down-step probability as a transition probability. The probability under
-- `transition φ N` that one step from `x` lowers the count of type `k` by one is
-- `downProb φ N k x`.
theorem sum_filter_transition_down (x : State N) (k : Fin 3) :
    ∑ y : State N with y.1 k + 1 = x.1 k, transition φ N x y = downProb φ N k x := by
  rw [sum_filter]
  have := sum_transition_mul (φ := φ) x (fun y => if (y : Fin 3 → ℕ) k + 1 = x.1 k then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  have hx0 : ¬ (x.1 k + 1 = x.1 k) := by omega
  simp only [hx0, ite_false, zero_add, sub_zero]
  have hterm : ∀ m, ∀ l ∈ univ.erase m, (replaceProb φ N x m l *
      (if (moveTo x m l : Fin 3 → ℕ) k + 1 = x.1 k then 1 else 0)) =
      if l = k then replaceProb φ N x m l else 0 := by
    intro m l hl
    have hlm : l ≠ m := ne_of_mem_erase hl
    by_cases hx : x.1 l = 0
    · simp [replaceProb_eq_zero_of_right _ _ hx]
    rw [moveTo_val x (Nat.pos_of_ne_zero hx)]
    by_cases hlk : l = k
    · subst hlk
      rw [replace_apply_right _ (Ne.symm hlm)]
      have : x.1 l - 1 + 1 = x.1 l := by omega
      simp [this]
    · have : replace x m l k + 1 ≠ x.1 k := by
        rw [replace_apply]
        split_ifs <;> omega
      simp [this, hlk]
  rw [sum_congr rfl fun m _ => sum_congr rfl (hterm m), downProb]
  simp only [sum_ite_eq', mem_erase, ne_eq, mem_univ, and_true]
  rw [← sum_filter]
  congr 1
  ext m
  simp [eq_comm]

/-! ### Fixation probabilities -/

theorem vertex_val (k : Fin 3) : ((vertex N k : State N) : Fin 3 → ℕ) = Pi.single k N := rfl

theorem vertex_apply_self (k : Fin 3) : (vertex N k : Fin 3 → ℕ) k = N := by
  simp [vertex_val]

theorem vertex_apply_of_ne {k l : Fin 3} (hlk : l ≠ k) : (vertex N k : Fin 3 → ℕ) l = 0 := by
  simp [vertex_val, hlk]

-- A state in which type `k` has all `N` individuals is the vertex of type `k`.
theorem eq_vertex_of_apply_eq {x : State N} {k : Fin 3} (hx : x.1 k = N) : x = vertex N k := by
  apply Subtype.ext
  funext m
  have hs := x.2
  rw [vertex_val, Pi.single_apply]
  split_ifs with hmk
  · subst hmk; exact hx
  · rw [← add_sum_erase _ _ (mem_univ k), hx] at hs
    have h0 : ∑ m ∈ univ.erase k, x.1 m = 0 := by omega
    exact (sum_eq_zero_iff.mp h0) m (mem_erase.mpr ⟨hmk, mem_univ m⟩)

theorem exists_ne_pos {x : State N} {k : Fin 3} (hx : x.1 k < N) :
    ∃ l, l ≠ k ∧ 0 < x.1 l := by
  by_contra! h
  have : ∑ m, x.1 m = x.1 k :=
    Fintype.sum_eq_single k fun m hm => Nat.le_zero.mp (h m hm)
  omega

-- The mixed states that are not vertices
theorem not_mixed_vertex (k : Fin 3) :
    ¬ ∃ m l : Fin 3, m ≠ l ∧ 0 < (vertex N k : Fin 3 → ℕ) m ∧ 0 < (vertex N k : Fin 3 → ℕ) l := by
  rintro ⟨m, l, hml, hm, hl⟩
  by_cases hmk : m = k
  · subst hmk; rw [vertex_apply_of_ne (Ne.symm hml)] at hl; omega
  · rw [vertex_apply_of_ne hmk] at hm; omega

-- Monomorphic states absorb. For every type `k`, `transition φ N` stays at `vertex N k`
-- with probability `1`.
theorem transition_vertex_vertex (k : Fin 3) :
    transition φ N (vertex N k) (vertex N k) = 1 := by
  have hW : moveProb φ N (vertex N k) = 0 :=
    sum_eq_zero fun m _ => sum_eq_zero fun l hl =>
      replaceProb_eq_zero_of_not_mixed (not_mixed_vertex k) (Ne.symm (ne_of_mem_erase hl))
  simp only [transition, ite_true, hW, sub_zero]
  rw [add_eq_left]
  refine sum_eq_zero fun m _ => sum_eq_zero fun l hl => ?_
  rw [ite_eq_right (fun h => replace_ne _ (Ne.symm (ne_of_mem_erase hl)) h.symm)]

-- Every type present can fix. If `PositiveFitness φ N` holds and `N ≠ 0`, then from every
-- state `x` with `x k > 0` the chain `transition φ N` reaches `vertex N k` with positive
-- probability: `Pⁿ(x, vertex N k) > 0` for some `n`.
theorem exists_pow_vertex_pos (hφ : PositiveFitness φ N) (k : Fin 3) :
    ∀ x : State N, 0 < x.1 k → ∃ n, 0 < (transition φ N ^ n) x (vertex N k) := by
  have key : ∀ d, ∀ x : State N, 0 < x.1 k → x.1 k + d = N →
      ∃ n, 0 < (transition φ N ^ n) x (vertex N k) := by
    intro d
    induction d with
    | zero =>
      intro x _ hx
      refine ⟨0, ?_⟩
      rw [eq_vertex_of_apply_eq (x := x) (k := k) (by omega), pow_zero, Matrix.one_apply_eq]
      exact one_pos
    | succ d ih =>
      intro x hk hx
      obtain ⟨l, hlk, hl⟩ := exists_ne_pos (x := x) (k := k) (by omega)
      have hy : ((moveTo x k l : State N) : Fin 3 → ℕ) k = x.1 k + 1 := by
        rw [moveTo_val x hl, replace_apply_left _ (Ne.symm hlk)]
      obtain ⟨n, hn⟩ := ih (moveTo x k l) (by omega) (by omega)
      exact ⟨n + 1, Matrix.pow_succ_apply_pos (transition_mem_rowStochastic hφ)
        (transition_moveTo_pos hφ (Ne.symm hlk) hk hl) hn⟩
  intro x hx
  have : x.1 k ≤ N := apply_le x k
  exact key (N - x.1 k) x hx (by omega)

-- Fixation probabilities are limits. If `PositiveFitness φ N` holds, then for every type `k`
-- and state `x`, `Pⁿ(x, vertex N k)` tends to `fixationProb φ N k x` as `n → ∞`, where
-- `P = transition φ N`.
theorem fixationProb_tendsto (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    Tendsto (fun n => (transition φ N ^ n) x (vertex N k)) atTop (𝓝 (fixationProb φ N k x)) :=
  Matrix.tendsto_pow_apply_of_absorbing (transition_mem_rowStochastic hφ)
    (transition_vertex_vertex k) x

-- The fixation probabilities solve the first-step equations at every state.
theorem fixationProb_eq_sum (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    fixationProb φ N k x = ∑ y, transition φ N x y * fixationProb φ N k y :=
  Matrix.limUnder_pow_apply_eq_sum_of_absorbing (transition_mem_rowStochastic hφ)
    (transition_vertex_vertex k) x

theorem fixationProb_vertex_self (hφ : PositiveFitness φ N) (k : Fin 3) :
    fixationProb φ N k (vertex N k) = 1 :=
  Matrix.limUnder_pow_apply_self_of_absorbing (transition_mem_rowStochastic hφ)
    (transition_vertex_vertex k)

theorem fixationProb_nonneg (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    0 ≤ fixationProb φ N k x :=
  Matrix.limUnder_pow_apply_nonneg (transition_mem_rowStochastic hφ) (transition_vertex_vertex k) x

theorem fixationProb_le_one (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    fixationProb φ N k x ≤ 1 :=
  Matrix.limUnder_pow_apply_le_one (transition_mem_rowStochastic hφ) (transition_vertex_vertex k) x

-- An absent type never fixes. If `N ≠ 0` and type `k` is absent from `x`, then
-- `fixationProb φ N k x = 0`.
theorem fixationProb_of_absent (hN : N ≠ 0) {k : Fin 3} {x : State N} (hx : x.1 k = 0) :
    fixationProb φ N k x = 0 := by
  have hpow : ∀ n, ∀ y : State N, y.1 k = 0 → (transition φ N ^ n) y (vertex N k) = 0 := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [pow_zero, Matrix.one_apply_ne]
      intro h
      have := congrArg (fun z : State N => (z : Fin 3 → ℕ) k) h
      simp only [vertex_apply_self] at this
      omega
    | succ n ih =>
      intro y hy
      rw [pow_succ', Matrix.mul_apply]
      refine sum_eq_zero fun z _ => ?_
      by_cases hz : transition φ N y z = 0
      · rw [hz, zero_mul]
      · rw [ih z (transition_absent hy hz), mul_zero]
  have : (fun n => (transition φ N ^ n) x (vertex N k)) = fun _ => 0 := funext fun n => hpow n x hx
  rw [fixationProb, this]
  exact tendsto_const_nhds.limUnder_eq


/-! ### Well-posedness and the maximum principle -/

/-- **Uniqueness of the three-strategy Moran fixation probabilities.** Let `PositiveFitness φ N`
hold, `N ≠ 0`, and let `k` be a type. The linear system `u(x) = ∑_y P(x, y) u(y)` at every state `x`
other than `vertex N k` in which type `k` is present, with `u(vertex N k) = 1` and `u(x) = 0`
wherever type `k` is absent, has exactly one solution `u`, the fixation probability
`fixationProb φ N k` of type `k`; here `P = transition φ N`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 1 (uniqueness of `α`, `β` and `γ`), for this system written on the whole of `Λ_N`; derived
here from `Matrix.eq_of_harmonic`. -/
theorem existsUnique_fixationProb (hφ : PositiveFitness φ N) (hN : N ≠ 0) (k : Fin 3) :
    ∃! u : State N → ℝ, (∀ x, x ≠ vertex N k → 0 < x.1 k →
        u x = ∑ y, transition φ N x y * u y) ∧ u (vertex N k) = 1 ∧
      ∀ x : State N, x.1 k = 0 → u x = 0 := by
  refine ⟨fixationProb φ N k, ⟨fun x _ _ => fixationProb_eq_sum hφ k x,
    fixationProb_vertex_self hφ k, fun x hx => fixationProb_of_absent hN hx⟩, ?_⟩
  rintro u ⟨hu, hv, h0⟩
  funext x
  set B : Set (State N) := {x | x = vertex N k ∨ x.1 k = 0}
  refine Matrix.eq_of_harmonic (transition_mem_rowStochastic hφ) (B := B) ?_ ?_
    (fun y _ => fixationProb_eq_sum hφ k y) ?_ x
  · intro y hy
    have hyk : 0 < y.1 k := Nat.pos_of_ne_zero fun h => hy (Or.inr h)
    obtain ⟨n, hn⟩ := exists_pow_vertex_pos hφ k y hyk
    exact ⟨n, vertex N k, Or.inl rfl, hn⟩
  · intro y hy
    exact hu y (fun h => hy (Or.inl h)) (Nat.pos_of_ne_zero fun h => hy (Or.inr h))
  · rintro b (rfl | hb)
    · rw [hv, fixationProb_vertex_self hφ k]
    · rw [h0 b hb, fixationProb_of_absent hN hb]

-- Uniqueness from the boundary values. Let `PositiveFitness φ N` hold. If
-- `u(x) = ∑_y P(x, y) u(y)` at every state `x` in which all three types are present, and `u` equals
-- the fixation probability `fixationProb φ N k` of type `k` at every state in which some type is
-- absent, then `u = fixationProb φ N k`; here `P = transition φ N`.
theorem eq_fixationProb_of_boundary (hφ : PositiveFitness φ N) (k : Fin 3)
    {u : State N → ℝ} (hu : ∀ x : State N, (∀ m, 0 < x.1 m) → u x = ∑ y, transition φ N x y * u y)
    (hb : ∀ x : State N, (∃ m, x.1 m = 0) → u x = fixationProb φ N k x) :
    u = fixationProb φ N k := by
  funext x
  refine Matrix.eq_of_harmonic (transition_mem_rowStochastic hφ) (B := {x | ∃ m, x.1 m = 0}) ?_
    (fun y hy => hu y fun m => Nat.pos_of_ne_zero fun h => hy ⟨m, h⟩)
    (fun y _ => fixationProb_eq_sum hφ k y) hb x
  intro y hy
  have hyk : 0 < y.1 k := Nat.pos_of_ne_zero fun h => hy ⟨k, h⟩
  obtain ⟨n, hn⟩ := exists_pow_vertex_pos hφ k y hyk
  refine ⟨n, vertex N k, ⟨k + 1, vertex_apply_of_ne ?_⟩, hn⟩
  fin_cases k <;> decide

/-- **Interior points of a region of the three-strategy Moran mesh.** A state `x` is an interior
point of a set `R` of states when all three types are present in `x` and each of its six neighbours
on the mesh `Λ_N`, the states `x_{k ← l}` (`k ≠ l`) reached when an offspring of type `k` replaces
an individual of type `l`, lies in `R`; the other states of `R` are its border points.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.3, before Proposition 1. -/
def IsMeshInterior (R : Set (State N)) (x : State N) : Prop :=
  (∀ m, 0 < x.1 m) ∧ ∀ k l : Fin 3, k ≠ l → moveTo x k l ∈ R

-- From a point of `R`, the chain reaches a border point of `R` with positive probability.
theorem exists_pow_border_pos (hφ : PositiveFitness φ N) (R : Set (State N)) :
    ∀ x ∈ R, ∃ n, ∃ b ∈ R, ¬ IsMeshInterior R b ∧ 0 < (transition φ N ^ n) x b := by
  have key : ∀ d, ∀ x ∈ R, x.1 0 + d = N →
      ∃ n, ∃ b ∈ R, ¬ IsMeshInterior R b ∧ 0 < (transition φ N ^ n) x b := by
    intro d
    induction d with
    | zero =>
      intro x hx hd
      refine ⟨0, x, hx, fun h => ?_, by simp⟩
      have h1 := h.1 1
      have : x.1 0 + x.1 1 + x.1 2 = N := by simpa [Fin.sum_univ_three] using x.2
      omega
    | succ d ih =>
      intro x hx hd
      by_cases hint : IsMeshInterior R x
      · have hy : ((moveTo x 0 1 : State N) : Fin 3 → ℕ) 0 = x.1 0 + 1 := by
          rw [moveTo_val x (hint.1 1), replace_apply_left _ (by decide)]
        obtain ⟨n, b, hb, hbi, hn⟩ := ih (moveTo x 0 1) (hint.2 0 1 (by decide)) (by omega)
        exact ⟨n + 1, b, hb, hbi, Matrix.pow_succ_apply_pos (transition_mem_rowStochastic hφ)
          (transition_moveTo_pos hφ (by decide) (hint.1 0) (hint.1 1)) hn⟩
      · exact ⟨0, x, hx, hint, by simp⟩
  intro x hx
  exact key (N - x.1 0) x hx (by have := apply_le x 0; omega)

/-- **Maximum principle for the three-strategy Moran process.** Let `PositiveFitness φ N` hold and
let `R` be a set of states. If `u(x) = ∑_y P(x, y) u(y)` at every interior point `x` of `R`
(`IsMeshInterior`), where `P = transition φ N`, then for every `x ∈ R` some border point `b` of
`R` has `u(x) ≤ u(b)`: the maximum of `u` on a nonempty `R` is attained at a border point.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Proposition 1, for connected regions and the fixation probabilities; derived here, for any region,
from `Matrix.nonpos_of_harmonic`. -/
theorem exists_border_le (hφ : PositiveFitness φ N) (R : Set (State N)) {u : State N → ℝ}
    (hu : ∀ x ∈ R, IsMeshInterior R x → u x = ∑ y, transition φ N x y * u y) {x : State N}
    (hx : x ∈ R) : ∃ b ∈ R, ¬ IsMeshInterior R b ∧ u x ≤ u b := by
  classical
  set Bd : Finset (State N) := univ.filter fun b => b ∈ R ∧ ¬ IsMeshInterior R b
  obtain ⟨n₀, b₀, hb₀, hb₀i, -⟩ := exists_pow_border_pos hφ R x hx
  have hne : Bd.Nonempty := ⟨b₀, by simp [Bd, hb₀, hb₀i]⟩
  obtain ⟨b, hbBd, hbmax⟩ := Bd.exists_mem_eq_sup' hne u
  have hb : b ∈ R ∧ ¬ IsMeshInterior R b := by simpa [Bd] using hbBd
  refine ⟨b, hb.1, hb.2, ?_⟩
  set c := Bd.sup' hne u
  have hP := transition_mem_rowStochastic hφ
  have key := Matrix.nonpos_of_harmonic hP (B := {y | ¬ (y ∈ R ∧ IsMeshInterior R y)})
    (d := fun y => if y ∈ R then u y - c else -1) ?_ ?_ ?_ x
  · simp only [hx, ite_true] at key
    linarith
  · intro y hy
    obtain ⟨n, b', hb', hb'i, hn⟩ := exists_pow_border_pos hφ R y (not_not.mp hy).1
    exact ⟨n, b', fun h => hb'i h.2, hn⟩
  · intro y hy
    have hy' := not_not.mp hy
    have hsupp : ∀ z, transition φ N y z ≠ 0 → z ∈ R := by
      intro z hz
      by_cases hzy : z = y
      · rw [hzy]; exact hy'.1
      obtain ⟨k, l, hkl, -, hl, hzr⟩ := exists_of_transition_ne_zero hz hzy
      have : z = moveTo y k l := Subtype.ext (by rw [moveTo_val y hl]; exact hzr)
      rw [this]
      exact hy'.2.2 k l hkl
    have hsum : ∑ z, transition φ N y z * (if z ∈ R then u z - c else -1) =
        ∑ z, transition φ N y z * (u z - c) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : transition φ N y z = 0
      · simp [hz]
      · simp [hsupp z hz]
    simp only [hy'.1, ite_true]
    rw [hsum]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Matrix.sum_row_of_mem_rowStochastic hP y,
      one_mul]
    rw [← hu y hy'.1 hy'.2]
  · intro y hy
    by_cases hyR : y ∈ R
    · have hyi : ¬ IsMeshInterior R y := fun h => hy ⟨hyR, h⟩
      simp only [hyR, ite_true, sub_nonpos]
      exact Bd.le_sup' u (by simp [Bd, hyR, hyi])
    · simp [hyR]

-- Minimum principle for the three-strategy Moran process. Under the hypotheses of
-- `exists_border_le`, for every `x ∈ R` some border point `b` of `R` has `u(b) ≤ u(x)`: the minimum
-- of `u` on a nonempty `R` is attained at a border point.
theorem exists_border_ge (hφ : PositiveFitness φ N) (R : Set (State N)) {u : State N → ℝ}
    (hu : ∀ x ∈ R, IsMeshInterior R x → u x = ∑ y, transition φ N x y * u y) {x : State N}
    (hx : x ∈ R) : ∃ b ∈ R, ¬ IsMeshInterior R b ∧ u b ≤ u x := by
  obtain ⟨b, hb, hbi, hle⟩ := exists_border_le hφ R (u := fun y => -u y) (fun y hy hyi => by
    simp only [mul_neg, sum_neg_distrib, neg_inj]
    exact hu y hy hyi) hx
  exact ⟨b, hb, hbi, by linarith⟩

/-- **The three-strategy Moran fixation probabilities add up to one.** If `PositiveFitness φ N`
holds and `N ≠ 0`, then `fixationProb φ N 0 x + fixationProb φ N 1 x + fixationProb φ N 2 x = 1` at
every state `x`: one of the three types fixes with probability one.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Section 2.3 and the proof of Corollary 1; derived here from `Matrix.eq_of_harmonic`. -/
theorem sum_fixationProb (hφ : PositiveFitness φ N) (hN : N ≠ 0) (x : State N) :
    fixationProb φ N 0 x + fixationProb φ N 1 x + fixationProb φ N 2 x = 1 := by
  have hP := transition_mem_rowStochastic hφ
  have hvert : ∀ m k : Fin 3, k ≠ m → fixationProb φ N k (vertex N m) = 0 := fun m k hkm =>
    fixationProb_of_absent hN (vertex_apply_of_ne hkm)
  refine Matrix.eq_of_harmonic hP (B := {y | ∃ m, y = vertex N m})
    (f := fun y => fixationProb φ N 0 y + fixationProb φ N 1 y + fixationProb φ N 2 y)
    (g := fun _ => 1) ?_ ?_ ?_ ?_ x
  · intro y hy
    have : ∃ m, 0 < y.1 m := by
      by_contra! h
      have : ∑ m, y.1 m = 0 := sum_eq_zero fun m _ => Nat.le_zero.mp (h m)
      exact hN (y.2 ▸ this)
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := exists_pow_vertex_pos hφ m y hm
    exact ⟨n, vertex N m, ⟨m, rfl⟩, hn⟩
  · intro y _
    simp only [mul_add, sum_add_distrib, ← fixationProb_eq_sum hφ]
  · intro y _
    simp [Matrix.sum_row_of_mem_rowStochastic hP y]
  · rintro b ⟨m, rfl⟩
    fin_cases m
    · simp [fixationProb_vertex_self hφ, hvert 0 1 (by decide), hvert 0 2 (by decide)]
    · simp [fixationProb_vertex_self hφ, hvert 1 0 (by decide), hvert 1 2 (by decide)]
    · simp [fixationProb_vertex_self hφ, hvert 2 0 (by decide), hvert 2 1 (by decide)]


/-! ### Edge states and the up- and down-step probabilities -/

-- The state with `min i N` individuals of type `k` and the others of type `l`.
def edgeState (N : ℕ) (k l : Fin 3) (i : ℕ) : State N :=
  ⟨Pi.single k (min i N) + Pi.single l (N - min i N), by
    simp only [Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ, ite_true]
    omega⟩

theorem edgeState_apply_left {k l : Fin 3} (hkl : k ≠ l) {i : ℕ} (hi : i ≤ N) :
    (edgeState N k l i : Fin 3 → ℕ) k = i := by
  simp [edgeState, hkl, min_eq_left hi]

theorem edgeState_apply_right {k l : Fin 3} (hkl : k ≠ l) {i : ℕ} (hi : i ≤ N) :
    (edgeState N k l i : Fin 3 → ℕ) l = N - i := by
  simp [edgeState, Ne.symm hkl, min_eq_left hi]

theorem edgeState_apply_of_ne {k l m : Fin 3} (hmk : m ≠ k) (hml : m ≠ l) (i : ℕ) :
    (edgeState N k l i : Fin 3 → ℕ) m = 0 := by
  simp [edgeState, hmk, hml]

-- A state in which the third type `m` is absent lies on the edge of the types `k` and `l`.
theorem eq_edgeState {k l m : Fin 3} (hkl : k ≠ l) (hmk : m ≠ k) (hml : m ≠ l) {x : State N}
    (hx : x.1 m = 0) : x = edgeState N k l (x.1 k) := by
  have hs : x.1 k + x.1 l + x.1 m = N := by
    have h2 := x.2
    simp only [Fin.sum_univ_three] at h2
    fin_cases k <;> fin_cases l <;> fin_cases m <;> simp_all <;> omega
  have hk := apply_le x k
  apply Subtype.ext
  funext n
  by_cases hnk : n = k
  · subst hnk; rw [edgeState_apply_left hkl hk]
  by_cases hnl : n = l
  · subst hnl; rw [edgeState_apply_right hkl hk]; omega
  have hnm : n = m := by fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;> simp_all
  subst hnm
  rw [edgeState_apply_of_ne hmk hml, hx]

theorem upProb_eq_zero_of_absent {x : Fin 3 → ℕ} {k : Fin 3} (hk : x k = 0) :
    upProb φ N k x = 0 :=
  sum_eq_zero fun _ _ => replaceProb_eq_zero_of_left _ _ hk

theorem downProb_eq_zero_of_absent {x : Fin 3 → ℕ} {k : Fin 3} (hk : x k = 0) :
    downProb φ N k x = 0 :=
  sum_eq_zero fun _ _ => replaceProb_eq_zero_of_right _ _ hk

theorem upProb_vertex (k : Fin 3) : upProb φ N k (vertex N k) = 0 :=
  sum_eq_zero fun _ hl =>
    replaceProb_eq_zero_of_not_mixed (not_mixed_vertex k) (Ne.symm (ne_of_mem_erase hl))

theorem downProb_vertex (k : Fin 3) : downProb φ N k (vertex N k) = 0 :=
  sum_eq_zero fun _ hl =>
    replaceProb_eq_zero_of_not_mixed (not_mixed_vertex k) (ne_of_mem_erase hl)

theorem upProb_nonneg (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    0 ≤ upProb φ N k x :=
  sum_nonneg fun _ hl => replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hl))

theorem downProb_nonneg (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    0 ≤ downProb φ N k x :=
  sum_nonneg fun _ hl => replaceProb_nonneg hφ x (ne_of_mem_erase hl)

theorem upProb_pos (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3} (hlk : l ≠ k)
    (hk : 0 < x.1 k) (hl : 0 < x.1 l) : 0 < upProb φ N k x :=
  lt_of_lt_of_le (replaceProb_pos hφ (Ne.symm hlk) hk hl)
    (single_le_sum (fun _ hn => replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hn)))
      (mem_erase.mpr ⟨hlk, mem_univ l⟩))

theorem downProb_pos (hφ : PositiveFitness φ N) {x : State N} {k l : Fin 3} (hlk : l ≠ k)
    (hk : 0 < x.1 k) (hl : 0 < x.1 l) : 0 < downProb φ N k x :=
  lt_of_lt_of_le (replaceProb_pos hφ hlk hl hk)
    (single_le_sum (fun _ hn => replaceProb_nonneg hφ x (ne_of_mem_erase hn))
      (mem_erase.mpr ⟨hlk, mem_univ l⟩))

theorem upProb_add_downProb_le_one (hφ : PositiveFitness φ N) (k : Fin 3) (x : State N) :
    upProb φ N k x + downProb φ N k x ≤ 1 := by
  refine le_trans ?_ (moveProb_le_one hφ x)
  rw [moveProb, ← add_sum_erase _ _ (mem_univ k)]
  refine add_le_add le_rfl (sum_le_sum fun m hm => ?_)
  exact single_le_sum (fun n hn => replaceProb_nonneg hφ x (Ne.symm (ne_of_mem_erase hn)))
    (mem_erase.mpr ⟨Ne.symm (ne_of_mem_erase hm), mem_univ k⟩)

/-! ### Comparison with birth–death chains -/

-- Every state that is not monomorphic reaches a monomorphic state.
theorem exists_pow_vertices_pos (hφ : PositiveFitness φ N) (hN : N ≠ 0) (y : State N) :
    ∃ n, ∃ z ∈ {z : State N | ∃ m, z = vertex N m}, 0 < (transition φ N ^ n) y z := by
  have : ∃ m, 0 < y.1 m := by
    by_contra! h
    have : ∑ m, y.1 m = 0 := sum_eq_zero fun m _ => Nat.le_zero.mp (h m)
    exact hN (y.2 ▸ this)
  obtain ⟨m, hm⟩ := this
  obtain ⟨n, hn⟩ := exists_pow_vertex_pos hφ m y hm
  exact ⟨n, vertex N m, ⟨m, rfl⟩, hn⟩

theorem exists_ne (k : Fin 3) : ∃ l : Fin 3, l ≠ k := ⟨k + 1, by fin_cases k <;> decide⟩

/-- **Coupling lower bound for the three-strategy Moran process.** Let `PositiveFitness φ N`
hold, `N ≠ 0`, and let `k` be a type. Let `a`, `b` satisfy `BirthDeathChain.IsAbsorbingChain a b N`
(a birth–death chain on `{0, …, N}` with absorbing endpoints) with
`a (x k) ≤ upProb φ N k x` and `downProb φ N k x ≤ b (x k)` at every state `x` with
`0 < x k < N`. Then `BirthDeathChain.fixationProb a b N (x k) ≤ fixationProb φ N k x` at every
state `x`: the fixation probability of type `k` is at least that of the birth–death chain.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 2, which also assumes `a (i - 1) ≤ 1 - Z⁻_{ij}`; derived here without that assumption,
from `BirthDeathChain.fixationProb_comp_le_of_comparison`. -/
theorem bdFixationProb_le_fixationProb (hφ : PositiveFitness φ N) (hN : N ≠ 0) (k : Fin 3)
    {a b : ℕ → ℝ} (hab : BirthDeathChain.IsAbsorbingChain a b N)
    (hcomp : ∀ x : State N, 0 < x.1 k → x.1 k < N →
      a (x.1 k) ≤ upProb φ N k x ∧ downProb φ N k x ≤ b (x.1 k)) (x : State N) :
    BirthDeathChain.fixationProb a b N (x.1 k) ≤ fixationProb φ N k x := by
  have hP := transition_mem_rowStochastic hφ
  have hbpos : ∀ i, 0 < i → i < N → 0 < b i := by
    intro i hi0 hiN
    obtain ⟨l, hlk⟩ := exists_ne k
    have hek := edgeState_apply_left (N := N) (Ne.symm hlk) hiN.le
    have hel := edgeState_apply_right (N := N) (Ne.symm hlk) hiN.le
    have h := (hcomp (edgeState N k l i) (by omega) (by omega)).2
    have hpos := downProb_pos hφ (x := edgeState N k l i) hlk (by omega) (by omega)
    rw [hek] at h
    linarith
  refine BirthDeathChain.fixationProb_comp_le_of_comparison hP (B := {z | ∃ m, z = vertex N m})
    (fun y _ => exists_pow_vertices_pos hφ hN y) hab
    hbpos (κ := fun y => y.1 k) (fun y z hyz => transition_skipFree k hyz) (fun y hy => ?_)
    (fun y hy => ?_) (fun y _ => fixationProb_eq_sum hφ k y) ?_ x
  · have := sum_filter_transition_up (φ := φ) y k
    rw [this]
    rcases Nat.eq_zero_or_pos (y.1 k) with h0 | h0
    · rw [h0, hab.up_zero]; exact upProb_nonneg hφ k y
    rcases lt_or_ge (y.1 k) N with hlt | hge
    · exact (hcomp y h0 hlt).1
    · exact absurd ⟨k, eq_vertex_of_apply_eq (le_antisymm (apply_le y k) hge)⟩ hy
  · have := sum_filter_transition_down (φ := φ) y k
    rw [this]
    rcases Nat.eq_zero_or_pos (y.1 k) with h0 | h0
    · rw [downProb_eq_zero_of_absent h0, h0, hab.down_zero]
    rcases lt_or_ge (y.1 k) N with hlt | hge
    · exact (hcomp y h0 hlt).2
    · exact absurd ⟨k, eq_vertex_of_apply_eq (le_antisymm (apply_le y k) hge)⟩ hy
  · rintro z ⟨m, rfl⟩
    by_cases hmk : m = k
    · subst hmk
      simp only [vertex_apply_self]
      rw [hab.fixationProb_self, fixationProb_vertex_self hφ]
    · simp only [vertex_apply_of_ne (Ne.symm hmk)]
      rw [hab.fixationProb_zero hN, fixationProb_of_absent hN (vertex_apply_of_ne (Ne.symm hmk))]

/-- **Coupling upper bound for the three-strategy Moran process.** Let `PositiveFitness φ N`
hold, `N ≠ 0`, and let `k` be a type. Let `a`, `b` satisfy `BirthDeathChain.IsAbsorbingChain a b N`
(a birth–death chain on `{0, …, N}` with absorbing endpoints) with
`upProb φ N k x ≤ a (x k)` and `b (x k) ≤ downProb φ N k x` at every state `x` with
`0 < x k < N`. Then `fixationProb φ N k x ≤ BirthDeathChain.fixationProb a b N (x k)` at every
state `x`: the fixation probability of type `k` is at most that of the birth–death chain.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 3, which also assumes `b (i + 1) ≤ 1 - Z⁺_{ij}`; derived here without that assumption,
from `BirthDeathChain.le_fixationProb_comp_of_comparison`. -/
theorem fixationProb_le_bdFixationProb (hφ : PositiveFitness φ N) (hN : N ≠ 0) (k : Fin 3)
    {a b : ℕ → ℝ} (hab : BirthDeathChain.IsAbsorbingChain a b N)
    (hcomp : ∀ x : State N, 0 < x.1 k → x.1 k < N →
      upProb φ N k x ≤ a (x.1 k) ∧ b (x.1 k) ≤ downProb φ N k x) (x : State N) :
    fixationProb φ N k x ≤ BirthDeathChain.fixationProb a b N (x.1 k) := by
  have hP := transition_mem_rowStochastic hφ
  have hapos : ∀ i, 0 < i → i < N → 0 < a i := by
    intro i hi0 hiN
    obtain ⟨l, hlk⟩ := exists_ne k
    have hek := edgeState_apply_left (N := N) (Ne.symm hlk) hiN.le
    have hel := edgeState_apply_right (N := N) (Ne.symm hlk) hiN.le
    have h := (hcomp (edgeState N k l i) (by omega) (by omega)).1
    have hpos := upProb_pos hφ (x := edgeState N k l i) hlk (by omega) (by omega)
    rw [hek] at h
    linarith
  refine BirthDeathChain.le_fixationProb_comp_of_comparison hP (B := {z | ∃ m, z = vertex N m})
    (fun y _ => exists_pow_vertices_pos hφ hN y) hab
    hapos (κ := fun y => y.1 k) (fun y z hyz => transition_skipFree k hyz) (fun y hy => ?_)
    (fun y hy => ?_) (fun y _ => fixationProb_eq_sum hφ k y) ?_ x
  · have := sum_filter_transition_up (φ := φ) y k
    rw [this]
    rcases Nat.eq_zero_or_pos (y.1 k) with h0 | h0
    · rw [upProb_eq_zero_of_absent h0, h0, hab.up_zero]
    rcases lt_or_ge (y.1 k) N with hlt | hge
    · exact (hcomp y h0 hlt).1
    · exact absurd ⟨k, eq_vertex_of_apply_eq (le_antisymm (apply_le y k) hge)⟩ hy
  · have := sum_filter_transition_down (φ := φ) y k
    rw [this]
    rcases Nat.eq_zero_or_pos (y.1 k) with h0 | h0
    · rw [h0, hab.down_zero]; exact downProb_nonneg hφ k y
    rcases lt_or_ge (y.1 k) N with hlt | hge
    · exact (hcomp y h0 hlt).2
    · exact absurd ⟨k, eq_vertex_of_apply_eq (le_antisymm (apply_le y k) hge)⟩ hy
  · rintro z ⟨m, rfl⟩
    by_cases hmk : m = k
    · subst hmk
      simp only [vertex_apply_self]
      rw [hab.fixationProb_self, fixationProb_vertex_self hφ]
    · simp only [vertex_apply_of_ne (Ne.symm hmk)]
      rw [hab.fixationProb_zero hN, fixationProb_of_absent hN (vertex_apply_of_ne (Ne.symm hmk))]


/-! ### The extremizing states of the up- and down-step probabilities -/

theorem upProb_eq_mul (x : State N) (k : Fin 3) :
    upProb φ N k x = (x.1 k : ℝ) * φ k x / totalFitness φ x * (((N : ℝ) - x.1 k) / N) := by
  have hs : ∑ l ∈ univ.erase k, (x.1 l : ℝ) = N - x.1 k := by
    have : ((∑ l, x.1 l : ℕ) : ℝ) = N := by exact_mod_cast x.2
    rw [Nat.cast_sum, ← add_sum_erase _ _ (mem_univ k)] at this
    linarith
  unfold upProb replaceProb
  rw [← mul_sum, ← sum_div, hs]

theorem downProb_eq_mul (x : State N) (k : Fin 3) (hS : totalFitness φ x ≠ 0) :
    downProb φ N k x = (1 - (x.1 k : ℝ) * φ k x / totalFitness φ x) * ((x.1 k : ℝ) / N) := by
  have hs : ∑ l ∈ univ.erase k, (x.1 l : ℝ) * φ l x = totalFitness φ x - x.1 k * φ k x := by
    rw [totalFitness, ← add_sum_erase _ _ (mem_univ k)]
    ring
  unfold downProb replaceProb
  rw [← sum_mul, ← sum_div, hs, sub_div, div_self hS]

/-- **Three-strategy Moran extremizers of `Z⁺` and `Z⁻` coincide.** If `PositiveFitness φ N` holds,
then for two states `x`, `y` with the same number of individuals of type `k`,
`upProb φ N k x ≤ upProb φ N k y` exactly when `downProb φ N k y ≤ downProb φ N k x`. So, among the
states with a given count of type `k`, the states minimizing `Z⁺` are those maximizing `Z⁻`, and the
states maximizing `Z⁺` are those minimizing `Z⁻`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Proposition 2, from `Z⁺ = u (N - i) / N` and `Z⁻ = (1 - u) i / N` with `u = i f_{ij} / S_{ij}`. -/
theorem upProb_le_upProb_iff (hφ : PositiveFitness φ N) {k : Fin 3} {x y : State N}
    (hxy : x.1 k = y.1 k) :
    upProb φ N k x ≤ upProb φ N k y ↔ downProb φ N k y ≤ downProb φ N k x := by
  rcases Nat.eq_zero_or_pos (x.1 k) with h0 | h0
  · have h0' : y.1 k = 0 := hxy ▸ h0
    rw [upProb_eq_zero_of_absent h0, upProb_eq_zero_of_absent h0',
      downProb_eq_zero_of_absent h0, downProb_eq_zero_of_absent h0']
  rcases lt_or_ge (x.1 k) N with hlt | hge
  · obtain ⟨l, hlk, hl⟩ := exists_ne_pos hlt
    obtain ⟨l', hlk', hl'⟩ := exists_ne_pos (x := y) (hxy ▸ hlt)
    have hSx := totalFitness_pos hφ (Ne.symm hlk) h0 hl
    have hSy := totalFitness_pos hφ (Ne.symm hlk') (hxy ▸ h0) hl'
    rw [upProb_eq_mul, upProb_eq_mul, downProb_eq_mul _ _ hSx.ne', downProb_eq_mul _ _ hSy.ne',
      ← hxy]
    have hc : 0 < ((N : ℝ) - x.1 k) / N := by
      have : (x.1 k : ℝ) < N := by exact_mod_cast hlt
      have : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg (x.1 k) : (0 : ℝ) ≤ x.1 k)]
      exact div_pos (by linarith) this
    have hd : 0 < (x.1 k : ℝ) / N := by
      have : (0 : ℝ) < x.1 k := by exact_mod_cast h0
      have : (0 : ℝ) < N := by exact_mod_cast h0.trans hlt
      positivity
    set A := (x.1 k : ℝ) * φ k x / totalFitness φ x
    set B := (x.1 k : ℝ) * φ k y / totalFitness φ y
    constructor
    · intro h
      have := le_of_mul_le_mul_right h hc
      exact mul_le_mul_of_nonneg_right (by linarith) hd.le
    · intro h
      have := le_of_mul_le_mul_right h hd
      exact mul_le_mul_of_nonneg_right (by linarith) hc.le
  · have hx := eq_vertex_of_apply_eq (le_antisymm (apply_le x k) hge)
    have hyN : y.1 k = N := by have := apply_le x k; omega
    have hy := eq_vertex_of_apply_eq (x := y) (k := k) hyN
    rw [hx, hy]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- **Comparison chains of the three-strategy Moran process.** For a type `k` and `i ∈ ℕ`,
`lowUp φ N k i` is the minimum of `upProb φ N k x` over the states `x` with `x k = i`
(for `k = 0`: `a_i^low = min_j Z⁺_{ij}`), and `0` when there is no such state (`i > N`, as
`⨅` over an empty index is `0` in `ℝ`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(40). -/
noncomputable def lowUp (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨅ x : {x : State N // x.1 k = i}, upProb φ N k x

/-- **Down-steps of the lower three-strategy Moran comparison chain.** For a type `k` and `i ∈ ℕ`,
`lowDown φ N k i` is the maximum of `downProb φ N k x` over the states `x` with `x k = i` (for
`k = 0`: `b_i^low = max_j Z⁻_{ij}`), and `0` when there is no such state.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(40). -/
noncomputable def lowDown (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨆ x : {x : State N // x.1 k = i}, downProb φ N k x

/-- **Up-steps of the upper three-strategy Moran comparison chain.** For a type `k` and `i ∈ ℕ`,
`highUp φ N k i` is the maximum of `upProb φ N k x` over the states `x` with `x k = i` (for `k = 0`:
`a_i^up = max_j Z⁺_{ij}`), and `0` when there is no such state.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(41). -/
noncomputable def highUp (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨆ x : {x : State N // x.1 k = i}, upProb φ N k x

/-- **Down-steps of the upper three-strategy Moran comparison chain.** For a type `k` and `i ∈ ℕ`,
`highDown φ N k i` is the minimum of `downProb φ N k x` over the states `x` with `x k = i` (for
`k = 0`: `b_i^up = min_j Z⁻_{ij}`), and `0` when there is no such state.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(41). -/
noncomputable def highDown (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨅ x : {x : State N // x.1 k = i}, downProb φ N k x

theorem nonempty_level (k : Fin 3) {i : ℕ} (hi : i ≤ N) : Nonempty {x : State N // x.1 k = i} := by
  obtain ⟨l, hlk⟩ := exists_ne k
  exact ⟨⟨edgeState N k l i, edgeState_apply_left (Ne.symm hlk) hi⟩⟩

theorem lowUp_le (k : Fin 3) (x : State N) : lowUp φ N k (x.1 k) ≤ upProb φ N k x :=
  ciInf_le (Finite.bddBelow_range _) (⟨x, rfl⟩ : {y : State N // y.1 k = x.1 k})

theorem le_lowDown (k : Fin 3) (x : State N) : downProb φ N k x ≤ lowDown φ N k (x.1 k) :=
  le_ciSup (f := fun z : {y : State N // y.1 k = x.1 k} => downProb φ N k z)
    (Finite.bddAbove_range _) ⟨x, rfl⟩

theorem le_highUp (k : Fin 3) (x : State N) : upProb φ N k x ≤ highUp φ N k (x.1 k) :=
  le_ciSup (f := fun z : {y : State N // y.1 k = x.1 k} => upProb φ N k z)
    (Finite.bddAbove_range _) ⟨x, rfl⟩

theorem highDown_le (k : Fin 3) (x : State N) : highDown φ N k (x.1 k) ≤ downProb φ N k x :=
  ciInf_le (Finite.bddBelow_range _) (⟨x, rfl⟩ : {y : State N // y.1 k = x.1 k})

-- The extremizing states of the comparison chains. If `PositiveFitness φ N` holds and
-- `i ≤ N`, then one state `x` with `x k = i` attains both `lowUp φ N k i` (the minimum of `Z⁺`) and
-- `lowDown φ N k i` (the maximum of `Z⁻`), and one state `y` with `y k = i` attains both
-- `highUp φ N k i` (the maximum of `Z⁺`) and `highDown φ N k i` (the minimum of `Z⁻`).
theorem exists_extremizers (hφ : PositiveFitness φ N) (k : Fin 3) {i : ℕ} (hi : i ≤ N) :
    (∃ x : State N, x.1 k = i ∧ upProb φ N k x = lowUp φ N k i ∧
      downProb φ N k x = lowDown φ N k i) ∧
    ∃ y : State N, y.1 k = i ∧ upProb φ N k y = highUp φ N k i ∧
      downProb φ N k y = highDown φ N k i := by
  have := nonempty_level (N := N) k hi
  constructor
  · obtain ⟨⟨x, hx⟩, hxeq⟩ := exists_eq_ciInf_of_finite
      (f := fun x : {x : State N // x.1 k = i} => upProb φ N k x)
    refine ⟨x, hx, hxeq, le_antisymm (hx ▸ le_lowDown k x) (ciSup_le fun z => ?_)⟩
    have hle : upProb φ N k x ≤ upProb φ N k z :=
      hxeq ▸ ciInf_le (Finite.bddBelow_range _) z
    exact (upProb_le_upProb_iff hφ (hx.trans z.2.symm)).mp hle
  · obtain ⟨⟨y, hy⟩, hyeq⟩ := exists_eq_ciSup_of_finite
      (f := fun x : {x : State N // x.1 k = i} => upProb φ N k x)
    refine ⟨y, hy, hyeq, le_antisymm (le_ciInf fun z => ?_) (hy ▸ highDown_le k y)⟩
    have hle : upProb φ N k z ≤ upProb φ N k y :=
      hyeq ▸ le_ciSup (f := fun x : {x : State N // x.1 k = i} => upProb φ N k x)
        (Finite.bddAbove_range _) z
    exact (upProb_le_upProb_iff hφ (z.2.trans hy.symm)).mp hle

-- At the levels `0` and `N`, the up- and down-step probabilities vanish.
theorem upProb_eq_zero_of_level (k : Fin 3) {x : State N} (hx : x.1 k = 0 ∨ x.1 k = N) :
    upProb φ N k x = 0 ∧ downProb φ N k x = 0 := by
  rcases hx with hx | hx
  · exact ⟨upProb_eq_zero_of_absent hx, downProb_eq_zero_of_absent hx⟩
  · rw [eq_vertex_of_apply_eq hx]
    exact ⟨upProb_vertex k, downProb_vertex k⟩

-- The comparison chains are birth–death chains. If `PositiveFitness φ N` holds, then for
-- every type `k` both `(lowUp φ N k, lowDown φ N k)` and `(highUp φ N k, highDown φ N k)`
-- satisfy `BirthDeathChain.IsAbsorbingChain`: they are birth–death chains on `{0, …, N}` with
-- absorbing endpoints.
theorem isAbsorbingChain_comparison (hφ : PositiveFitness φ N) (k : Fin 3) :
    BirthDeathChain.IsAbsorbingChain (lowUp φ N k) (lowDown φ N k) N ∧
      BirthDeathChain.IsAbsorbingChain (highUp φ N k) (highDown φ N k) N := by
  have hend : ∀ i, i = 0 ∨ i = N → lowUp φ N k i = 0 ∧ lowDown φ N k i = 0 ∧
      highUp φ N k i = 0 ∧ highDown φ N k i = 0 := by
    intro i hi
    have hiN : i ≤ N := by omega
    obtain ⟨⟨x, hx, hxu, hxd⟩, ⟨y, hy, hyu, hyd⟩⟩ := exists_extremizers hφ k hiN
    have hx0 := upProb_eq_zero_of_level (φ := φ) k (x := x) (hx ▸ hi)
    have hy0 := upProb_eq_zero_of_level (φ := φ) k (x := y) (hy ▸ hi)
    exact ⟨hxu ▸ hx0.1, hxd ▸ hx0.2, hyu ▸ hy0.1, hyd ▸ hy0.2⟩
  have h0 := hend 0 (Or.inl rfl)
  have hNN := hend N (Or.inr rfl)
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h0.1, h0.2.1, hNN.1, hNN.2.1⟩,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, h0.2.2.1, h0.2.2.2, hNN.2.2.1, hNN.2.2.2⟩⟩
  all_goals obtain ⟨⟨x, hx, hxu, hxd⟩, ⟨y, hy, hyu, hyd⟩⟩ := exists_extremizers hφ k hi
  · rw [← hxu]; exact upProb_nonneg hφ k x
  · rw [← hxd]; exact downProb_nonneg hφ k x
  · rw [← hxu, ← hxd]; exact upProb_add_downProb_le_one hφ k x
  · rw [← hyu]; exact upProb_nonneg hφ k y
  · rw [← hyd]; exact downProb_nonneg hφ k y
  · rw [← hyu, ← hyd]; exact upProb_add_downProb_le_one hφ k y

/-- **Three-strategy Moran bounds by the extreme comparison chains.** If `PositiveFitness φ N` holds
and `N ≠ 0`, then for every type `k` and state `x`,
`π^low (x k) ≤ fixationProb φ N k x ≤ π^up (x k)`, where `π^low` and `π^up` are the fixation
probabilities (`BirthDeathChain.fixationProb`) of the comparison chains
`(lowUp φ N k, lowDown φ N k)` and `(highUp φ N k, highDown φ N k)`. This holds for every population
size `N ≥ 1`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 5, for large enough `N`; derived here for every `N ≥ 1`, from
`bdFixationProb_le_fixationProb` and `fixationProb_le_bdFixationProb`. -/
theorem comparison_bounds (hφ : PositiveFitness φ N) (hN : N ≠ 0) (k : Fin 3) (x : State N) :
    BirthDeathChain.fixationProb (lowUp φ N k) (lowDown φ N k) N (x.1 k) ≤ fixationProb φ N k x ∧
      fixationProb φ N k x ≤
        BirthDeathChain.fixationProb (highUp φ N k) (highDown φ N k) N (x.1 k) := by
  obtain ⟨hlow, hhigh⟩ := isAbsorbingChain_comparison hφ k
  exact ⟨bdFixationProb_le_fixationProb hφ hN k hlow
      (fun y _ _ => ⟨lowUp_le k y, le_lowDown k y⟩) x,
    fixationProb_le_bdFixationProb hφ hN k hhigh
      (fun y _ _ => ⟨le_highUp k y, highDown_le k y⟩) x⟩


/-! ### The edges of the triangle -/

theorem totalFitness_edgeState {k l : Fin 3} (hkl : k ≠ l) {i : ℕ} (hi : i ≤ N) :
    totalFitness φ (edgeState N k l i) =
      i * φ k (edgeState N k l i) + ((N : ℝ) - i) * φ l (edgeState N k l i) := by
  unfold totalFitness
  rw [← sum_subset (subset_univ {k, l}) fun n _ hn => by
    have hnk : n ≠ k := fun h => hn (by simp [h])
    have hnl : n ≠ l := fun h => hn (by simp [h])
    simp [edgeState_apply_of_ne hnk hnl], sum_pair hkl, edgeState_apply_left hkl hi,
    edgeState_apply_right hkl hi, Nat.cast_sub hi]

-- Up-step probability on an edge of the triangle. On the edge where only the types `k ≠ l` are
-- present, with `i ≤ N` individuals of type `k` and `N - i` of type `l`, the up-step probability of
-- type `k` is the two-strategy Moran probability `i f / (i f + (N - i) g) · (N - i) / N`, with `f`
-- and `g` the fitnesses of `k` and `l` there.
theorem upProb_edgeState {k l : Fin 3} (hkl : k ≠ l) {i : ℕ} (hi : i ≤ N) :
    upProb φ N k (edgeState N k l i) =
      i * φ k (edgeState N k l i) / (i * φ k (edgeState N k l i) +
        ((N : ℝ) - i) * φ l (edgeState N k l i)) * (((N : ℝ) - i) / N) := by
  rw [upProb_eq_mul, totalFitness_edgeState hkl hi, edgeState_apply_left hkl hi]

-- Down-step probability on an edge of the triangle. On the edge where only the types `k ≠ l` are
-- present, with `i ≤ N` individuals of type `k` and `N - i` of type `l`, if `PositiveFitness φ N`
-- holds, the down-step probability of type `k` is the two-strategy Moran probability `(N - i) g /
-- (i f + (N - i) g) · i / N`, with `f` and `g` the fitnesses of `k` and `l` there.
theorem downProb_edgeState (hφ : PositiveFitness φ N) {k l : Fin 3} (hkl : k ≠ l) {i : ℕ}
    (hi : i ≤ N) :
    downProb φ N k (edgeState N k l i) =
      ((N : ℝ) - i) * φ l (edgeState N k l i) / (i * φ k (edgeState N k l i) +
        ((N : ℝ) - i) * φ l (edgeState N k l i)) * ((i : ℝ) / N) := by
  have hek := edgeState_apply_left (N := N) hkl hi
  have hel := edgeState_apply_right (N := N) hkl hi
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [downProb_eq_zero_of_absent hek]
    simp
  rcases lt_or_ge i N with hlt | hge
  · have hS := totalFitness_pos hφ (x := edgeState N k l i) hkl (by omega) (by omega)
    rw [downProb_eq_mul _ _ hS.ne', hek]
    rw [totalFitness_edgeState hkl hi] at hS ⊢
    congr 1
    field_simp
    ring
  · have hiN : i = N := le_antisymm hi hge
    subst hiN
    rw [eq_vertex_of_apply_eq hek, downProb_vertex]
    simp

/-- **Edges of the three-strategy Moran triangle are two-strategy processes.** Let
`PositiveFitness φ N` hold, `N ≠ 0`, and let `k`, `l`, `m` be the three types. On the edge where
type `m` is absent, the fixation probability of type `k` is that of the birth–death chain with
up-step probabilities `a i = upProb φ N k (edgeState N k l i)` and down-step probabilities
`b i = downProb φ N k (edgeState N k l i)`, the two-strategy Moran process of the types `k` and `l`
(`upProb_edgeState`, `downProb_edgeState`), started from the number of individuals of type `k`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(25) and (26); derived here from `BirthDeathChain.IsAbsorbingChain.eq_fixationProb_of_up_pos`. -/
theorem fixationProb_eq_of_edge (hφ : PositiveFitness φ N) (hN : N ≠ 0) {k l m : Fin 3}
    (hkl : k ≠ l) (hmk : m ≠ k) (hml : m ≠ l) {x : State N} (hx : x.1 m = 0) :
    fixationProb φ N k x = BirthDeathChain.fixationProb
      (fun i => upProb φ N k (edgeState N k l i)) (fun i => downProb φ N k (edgeState N k l i)) N
      (x.1 k) := by
  have hek : ∀ i, i ≤ N → (edgeState N k l i : Fin 3 → ℕ) k = i :=
    fun i hi => edgeState_apply_left hkl hi
  have hel : ∀ i, i ≤ N → (edgeState N k l i : Fin 3 → ℕ) l = N - i :=
    fun i hi => edgeState_apply_right hkl hi
  have hem : ∀ i, (edgeState N k l i : Fin 3 → ℕ) m = 0 := fun i => edgeState_apply_of_ne hmk hml i
  have hvert : edgeState N k l N = vertex N k := eq_vertex_of_apply_eq (hek N le_rfl)
  have hab : BirthDeathChain.IsAbsorbingChain (fun i => upProb φ N k (edgeState N k l i))
      (fun i => downProb φ N k (edgeState N k l i)) N := by
    refine ⟨fun i _ => upProb_nonneg hφ k _, fun i _ => downProb_nonneg hφ k _,
      fun i _ => upProb_add_downProb_le_one hφ k _, ?_, ?_, ?_, ?_⟩
    · exact upProb_eq_zero_of_absent (hek 0 (Nat.zero_le _))
    · exact downProb_eq_zero_of_absent (hek 0 (Nat.zero_le _))
    · simp only [hvert]
      exact upProb_vertex k
    · simp only [hvert]
      exact downProb_vertex k
  have hapos : ∀ i, 0 < i → i < N → 0 < upProb φ N k (edgeState N k l i) := fun i hi0 hiN =>
    upProb_pos hφ (Ne.symm hkl) (by rw [hek i hiN.le]; exact hi0) (by rw [hel i hiN.le]; omega)
  have hP := transition_mem_rowStochastic hφ
  have hstep : ∀ i, 0 < i → i < N →
      fixationProb φ N k (edgeState N k l i) =
        upProb φ N k (edgeState N k l i) * fixationProb φ N k (edgeState N k l (i + 1)) +
        downProb φ N k (edgeState N k l i) * fixationProb φ N k (edgeState N k l (i - 1)) +
        (1 - upProb φ N k (edgeState N k l i) - downProb φ N k (edgeState N k l i)) *
          fixationProb φ N k (edgeState N k l i) := by
    intro i hi0 hiN
    have h1 := fixationProb_eq_sum hφ k (edgeState N k l i)
    have h2 : ∑ y, transition φ N (edgeState N k l i) y * fixationProb φ N k y =
        ∑ y, transition φ N (edgeState N k l i) y *
          fixationProb φ N k (edgeState N k l (y.1 k)) := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : transition φ N (edgeState N k l i) y = 0
      · simp [hy]
      · rw [← eq_edgeState hkl hmk hml (transition_absent (hem i) hy)]
    have h3 := Matrix.sum_mul_comp_eq_of_skipFree (x := edgeState N k l i)
      (Matrix.sum_row_of_mem_rowStochastic hP _)
      (κ := fun y : State N => y.1 k) (fun y hy => transition_skipFree k hy)
      (fun j => fixationProb φ N k (edgeState N k l j))
    rw [sum_filter_transition_up, sum_filter_transition_down, hek i hiN.le] at h3
    rw [h2, h3] at h1
    linear_combination h1
  have hmain := hab.eq_fixationProb_of_up_pos hN hapos
    (ψ := fun i => fixationProb φ N k (edgeState N k l i))
    (fixationProb_of_absent hN (hek 0 (Nat.zero_le _)))
    (by simp only [hvert]; exact fixationProb_vertex_self hφ k) hstep (apply_le x k)
  rw [← hmain]
  exact congrArg (fixationProb φ N k) (eq_edgeState hkl hmk hml hx)

/-! ### Frequency-independent fitnesses -/

-- Frequency-independent fitnesses. The fitness functions that give each type `k` the
-- constant fitness `c k`.
def constFitness (c : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℕ) → ℝ := fun k _ => c k

theorem positiveFitness_const {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k) :
    PositiveFitness (constFitness c) N :=
  fun _ k _ _ _ _ => hc k

-- The two-strategy Moran chain of relative fitness `r > 0` is a birth–death chain with absorbing
-- endpoints, whose fixation probability is `moranFixation r N`.
theorem isAbsorbingChain_moran {r : ℝ} (hr : 0 < r) :
    BirthDeathChain.IsAbsorbingChain (Moran.moranUp r N) (Moran.moranDown r N) N :=
  ⟨fun _ hi => Moran.moranUp_nonneg hr hi, fun _ hi => Moran.moranDown_nonneg hr hi,
    fun _ hi => Moran.moranUp_add_moranDown_le_one hr hi, by simp [Moran.moranUp],
    Moran.moranDown_zero r N, Moran.moranUp_last r N, by simp [Moran.moranDown]⟩

theorem bdFixationProb_moran {r : ℝ} (hr : 0 < r) (hN : N ≠ 0) {i : ℕ} (hi : i ≤ N) :
    BirthDeathChain.fixationProb (Moran.moranUp r N) (Moran.moranDown r N) N i =
      Moran.moranFixation r N i :=
  Moran.eq_moranFixation hr hN ((isAbsorbingChain_moran hr).fixationProb_zero hN)
    (isAbsorbingChain_moran hr).fixationProb_self
    (fun _ hi0 hiN => (isAbsorbingChain_moran hr).fixationProb_eq_firstStep hi0 hiN) i hi

-- The Moran up- and down-step probabilities for the relative fitness `c k / c l`, in terms of
-- `D = i c k + (N - i) c l`.
private theorem moran_fractions {ck cl : ℝ} (hk : 0 < ck) (hl : 0 < cl) {N i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    Moran.moranUp (ck / cl) N i = i * ck / (i * ck + (N - i) * cl) * ((N - i) / N) ∧
      Moran.moranDown (ck / cl) N i = (1 - i * ck / (i * ck + (N - i) * cl)) * (i / N) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi0
  have hNi : (0 : ℝ) < (N : ℝ) - i := by
    have : (i : ℝ) < N := by exact_mod_cast hiN
    linarith
  have hD : 0 < i * ck + (N - i) * cl := by positivity
  have hD' : 0 < ck / cl * i + (N - i) := by positivity
  constructor
  · unfold Moran.moranUp
    congr 1
    field_simp
  · unfold Moran.moranDown
    congr 1
    field_simp
    ring

/-- **Three-strategy Moran lower bound for constant fitnesses.** Let the types have constant
fitnesses `c k > 0`, `N ≠ 0`, and let `l` be a type at least as fit as every type other than `k`:
`c m ≤ c l` for every `m ≠ k`. Then
`moranFixation (c k / c l) N (x k) ≤ fixationProb (constFitness c) N k x` at every state `x`: type
`k` fixes at least as often as in a population of `x k` individuals of type `k` and `N - x k` of
type `l`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 4, for `c 0 > c 1 > c 2`; derived here from `bdFixationProb_le_fixationProb` and
`Moran.eq_moranFixation`. -/
theorem moranFixation_le_fixationProb_const {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k) (hN : N ≠ 0)
    {k l : Fin 3} (hl : ∀ m, m ≠ k → c m ≤ c l) (x : State N) :
    Moran.moranFixation (c k / c l) N (x.1 k) ≤ fixationProb (constFitness c) N k x := by
  have hr : 0 < c k / c l := div_pos (hc k) (hc l)
  rw [← bdFixationProb_moran hr hN (apply_le x k)]
  refine bdFixationProb_le_fixationProb (positiveFitness_const hc) hN k
    (isAbsorbingChain_moran hr) (fun y hy0 hyN => ?_) x
  obtain ⟨l', hl'k, hl'⟩ := exists_ne_pos hyN
  have hS := totalFitness_pos (positiveFitness_const hc (N := N)) (Ne.symm hl'k) hy0 hl'
  obtain ⟨hup, hdown⟩ := moran_fractions (hc k) (hc l) hy0 hyN
  have hsum : ∑ n ∈ univ.erase k, (y.1 n : ℝ) = N - y.1 k := by
    have : ((∑ n, y.1 n : ℕ) : ℝ) = N := by exact_mod_cast y.2
    rw [Nat.cast_sum, ← add_sum_erase _ _ (mem_univ k)] at this
    linarith
  have hSle : totalFitness (constFitness c) y ≤ y.1 k * c k + ((N : ℝ) - y.1 k) * c l := by
    unfold totalFitness constFitness
    rw [← add_sum_erase _ _ (mem_univ k), ← hsum, sum_mul]
    exact add_le_add le_rfl (sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (hl n (ne_of_mem_erase hn)) (Nat.cast_nonneg _))
  have hk' : (0 : ℝ) < y.1 k := by exact_mod_cast hy0
  have hNk : (0 : ℝ) ≤ (N : ℝ) - y.1 k := by
    have : (y.1 k : ℝ) < N := by exact_mod_cast hyN
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hy0.trans hyN
  have hfrac : (y.1 k : ℝ) * c k / (y.1 k * c k + ((N : ℝ) - y.1 k) * c l) ≤
      (y.1 k : ℝ) * c k / totalFitness (constFitness c) y :=
    div_le_div_of_nonneg_left (by have := hc k; positivity) hS hSle
  rw [upProb_eq_mul, downProb_eq_mul _ _ hS.ne', hup, hdown]
  simp only [constFitness]
  constructor
  · exact mul_le_mul_of_nonneg_right hfrac (div_nonneg hNk hNpos.le)
  · exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hk'.le hNpos.le)

/-- **Three-strategy Moran upper bound for constant fitnesses.** Let the types have constant
fitnesses `c k > 0`, `N ≠ 0`, and let `l` be a type at most as fit as every type other than `k`:
`c l ≤ c m` for every `m ≠ k`. Then
`fixationProb (constFitness c) N k x ≤ moranFixation (c k / c l) N (x k)` at every state `x`: type
`k` fixes at most as often as in a population of `x k` individuals of type `k` and `N - x k` of type
`l`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 4, for `c 0 > c 1 > c 2`; derived here from `fixationProb_le_bdFixationProb` and
`Moran.eq_moranFixation`. -/
theorem fixationProb_le_moranFixation_const {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k) (hN : N ≠ 0)
    {k l : Fin 3} (hl : ∀ m, m ≠ k → c l ≤ c m) (x : State N) :
    fixationProb (constFitness c) N k x ≤ Moran.moranFixation (c k / c l) N (x.1 k) := by
  have hr : 0 < c k / c l := div_pos (hc k) (hc l)
  rw [← bdFixationProb_moran hr hN (apply_le x k)]
  refine fixationProb_le_bdFixationProb (positiveFitness_const hc) hN k
    (isAbsorbingChain_moran hr) (fun y hy0 hyN => ?_) x
  obtain ⟨l', hl'k, hl'⟩ := exists_ne_pos hyN
  have hS := totalFitness_pos (positiveFitness_const hc (N := N)) (Ne.symm hl'k) hy0 hl'
  obtain ⟨hup, hdown⟩ := moran_fractions (hc k) (hc l) hy0 hyN
  have hsum : ∑ n ∈ univ.erase k, (y.1 n : ℝ) = N - y.1 k := by
    have : ((∑ n, y.1 n : ℕ) : ℝ) = N := by exact_mod_cast y.2
    rw [Nat.cast_sum, ← add_sum_erase _ _ (mem_univ k)] at this
    linarith
  have hSge : y.1 k * c k + ((N : ℝ) - y.1 k) * c l ≤ totalFitness (constFitness c) y := by
    unfold totalFitness constFitness
    rw [← add_sum_erase _ _ (mem_univ k), ← hsum, sum_mul]
    exact add_le_add le_rfl (sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (hl n (ne_of_mem_erase hn)) (Nat.cast_nonneg _))
  have hk' : (0 : ℝ) < y.1 k := by exact_mod_cast hy0
  have hNk : (0 : ℝ) ≤ (N : ℝ) - y.1 k := by
    have : (y.1 k : ℝ) < N := by exact_mod_cast hyN
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hy0.trans hyN
  have hD : 0 < y.1 k * c k + ((N : ℝ) - y.1 k) * c l := by have := hc k; have := hc l; positivity
  have hfrac : (y.1 k : ℝ) * c k / totalFitness (constFitness c) y ≤
      (y.1 k : ℝ) * c k / (y.1 k * c k + ((N : ℝ) - y.1 k) * c l) :=
    div_le_div_of_nonneg_left (by have := hc k; positivity) hD hSge
  rw [upProb_eq_mul, downProb_eq_mul _ _ hS.ne', hup, hdown]
  simp only [constFitness]
  constructor
  · exact mul_le_mul_of_nonneg_right hfrac (div_nonneg hNk hNpos.le)
  · exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hk'.le hNpos.le)

-- `moranFixation` in the form `(1 - r ^ (-i)) / (1 - r ^ (-N))` for `r ≠ 1`.
theorem moranFixation_eq_zpow {r : ℝ} (hr : r ≠ 1) (N i : ℕ) :
    Moran.moranFixation r N i = (1 - r ^ (-(i : ℤ))) / (1 - r ^ (-(N : ℤ))) := by
  simp [Moran.moranFixation, hr, zpow_neg, zpow_natCast, inv_pow]

/-- **Three-strategy Moran bounds for constant fitnesses `f > g > h > 0`.** If the types A, B and C
have the constant fitnesses `f > g > h > 0` and `N ≠ 0`, then at every state `x = (i, j, N - i - j)`

* `(1 - (f/g)^{-i}) / (1 - (f/g)^{-N}) ≤ α ≤ (1 - (f/h)^{-i}) / (1 - (f/h)^{-N})`,
* `(1 - (g/f)^{-j}) / (1 - (g/f)^{-N}) ≤ β ≤ (1 - (g/h)^{-j}) / (1 - (g/h)^{-N})`,
* `(1 - (h/f)^{-k}) / (1 - (h/f)^{-N}) ≤ γ ≤ (1 - (h/g)^{-k}) / (1 - (h/g)^{-N})`, `k = N - i - j`,

where `α`, `β`, `γ` are the fixation probabilities `fixationProb (constFitness ![f, g, h]) N t x`
of the types `t = 0, 1, 2`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 4, (35)–(37). -/
theorem fixationProb_bounds_const {f g h : ℝ} (hh : 0 < h) (hgh : h < g) (hfg : g < f)
    (hN : N ≠ 0) (x : State N) :
    ((1 - (f / g) ^ (-(x.1 0 : ℤ))) / (1 - (f / g) ^ (-(N : ℤ))) ≤
        fixationProb (constFitness ![f, g, h]) N 0 x ∧
      fixationProb (constFitness ![f, g, h]) N 0 x ≤
        (1 - (f / h) ^ (-(x.1 0 : ℤ))) / (1 - (f / h) ^ (-(N : ℤ)))) ∧
    ((1 - (g / f) ^ (-(x.1 1 : ℤ))) / (1 - (g / f) ^ (-(N : ℤ))) ≤
        fixationProb (constFitness ![f, g, h]) N 1 x ∧
      fixationProb (constFitness ![f, g, h]) N 1 x ≤
        (1 - (g / h) ^ (-(x.1 1 : ℤ))) / (1 - (g / h) ^ (-(N : ℤ)))) ∧
    ((1 - (h / f) ^ (-(x.1 2 : ℤ))) / (1 - (h / f) ^ (-(N : ℤ))) ≤
        fixationProb (constFitness ![f, g, h]) N 2 x ∧
      fixationProb (constFitness ![f, g, h]) N 2 x ≤
        (1 - (h / g) ^ (-(x.1 2 : ℤ))) / (1 - (h / g) ^ (-(N : ℤ)))) := by
  have hg : 0 < g := hh.trans hgh
  have hf : 0 < f := hg.trans hfg
  have hc : ∀ k, 0 < (![f, g, h] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> simp [hf, hg, hh]
  have hne : ∀ {a b : ℝ}, 0 < b → a ≠ b → a / b ≠ 1 := fun hb hab h' =>
    hab ((div_eq_one_iff_eq hb.ne').mp h')
  have key := fun (k l : Fin 3) (hl : ∀ m, m ≠ k → (![f, g, h] : Fin 3 → ℝ) m ≤
      (![f, g, h] : Fin 3 → ℝ) l) => moranFixation_le_fixationProb_const hc hN hl x
  have key' := fun (k l : Fin 3) (hl : ∀ m, m ≠ k → (![f, g, h] : Fin 3 → ℝ) l ≤
      (![f, g, h] : Fin 3 → ℝ) m) => fixationProb_le_moranFixation_const hc hN hl x
  have e0 : (![f, g, h] : Fin 3 → ℝ) 0 = f := rfl
  have e1 : (![f, g, h] : Fin 3 → ℝ) 1 = g := rfl
  have e2 : (![f, g, h] : Fin 3 → ℝ) 2 = h := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := key 0 1 (by
      intro m hm; fin_cases m <;> simp [hgh.le] at hm ⊢)
    rw [e0, e1] at this
    rwa [moranFixation_eq_zpow (hne hg hfg.ne')] at this
  · have := key' 0 2 (by
      intro m hm; fin_cases m <;> simp [hgh.le] at hm ⊢)
    rw [e0, e2] at this
    rwa [moranFixation_eq_zpow (hne hh (hgh.trans hfg).ne')] at this
  · have := key 1 0 (by
      intro m hm; fin_cases m <;> simp [(hgh.trans hfg).le] at hm ⊢)
    rw [e1, e0] at this
    rwa [moranFixation_eq_zpow (hne hf hfg.ne)] at this
  · have := key' 1 2 (by
      intro m hm; fin_cases m <;> simp [(hgh.trans hfg).le] at hm ⊢)
    rw [e1, e2] at this
    rwa [moranFixation_eq_zpow (hne hh hgh.ne')] at this
  · have := key 2 0 (by
      intro m hm; fin_cases m <;> simp [hfg.le] at hm ⊢)
    rw [e2, e0] at this
    rwa [moranFixation_eq_zpow (hne hf (hgh.trans hfg).ne)] at this
  · have := key' 2 1 (by
      intro m hm; fin_cases m <;> simp [hfg.le] at hm ⊢)
    rw [e2, e1] at this
    rwa [moranFixation_eq_zpow (hne hg hgh.ne)] at this


-- For `r > 1`, the two-strategy fixation probability from `i` is at least `1 - r⁻¹ ^ i`.
theorem one_sub_pow_le_moranFixation {r : ℝ} (hr : 1 < r) (hN : N ≠ 0) (i : ℕ) :
    1 - r⁻¹ ^ i ≤ Moran.moranFixation r N i := by
  have hρ0 : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr.le)
  have hρ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hden : 0 < 1 - r⁻¹ ^ N := sub_pos.mpr (pow_lt_one₀ hρ0 hρ1 hN)
  have hden1 : 1 - r⁻¹ ^ N ≤ 1 := by linarith [pow_nonneg hρ0 N]
  have hnum : 0 ≤ 1 - r⁻¹ ^ i := sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1.le)
  rw [Moran.moranFixation, ite_eq_right hr.ne']
  exact le_div_self hnum hden hden1

/-- **The fittest type fixes in large three-strategy Moran populations.** Let the types A, B and C
have the constant fitnesses `f > g > h > 0`, and for each population size `N` let `x N` be a state
whose fraction `(x N) 0 / N` of A individuals tends to `a > 0`. Then, as `N → ∞`, the fixation
probability of A from `x N` tends to `1`, and those of B and C tend to `0`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Corollary 1, for the states `([N x], [N y])`; derived here, for any states with these fractions,
from `moranFixation_le_fixationProb_const` and `sum_fixationProb`. -/
theorem tendsto_fixationProb_const {f g h : ℝ} (hh : 0 < h) (hgh : h < g) (hfg : g < f) {a : ℝ}
    (ha : 0 < a) (x : (N : ℕ) → State N)
    (hx : Tendsto (fun N : ℕ => ((x N).1 0 : ℝ) / N) atTop (𝓝 a)) :
    Tendsto (fun N => fixationProb (constFitness ![f, g, h]) N 0 (x N)) atTop (𝓝 1) ∧
      Tendsto (fun N => fixationProb (constFitness ![f, g, h]) N 1 (x N)) atTop (𝓝 0) ∧
      Tendsto (fun N => fixationProb (constFitness ![f, g, h]) N 2 (x N)) atTop (𝓝 0) := by
  have hg : 0 < g := hh.trans hgh
  have hf : 0 < f := hg.trans hfg
  have hc : ∀ k, 0 < (![f, g, h] : Fin 3 → ℝ) k := by
    intro k; fin_cases k <;> simp [hf, hg, hh]
  -- the number of A individuals tends to infinity
  have hiR : Tendsto (fun N : ℕ => ((x N).1 0 : ℝ)) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop ha hx tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp
  have hi : Tendsto (fun N => (x N).1 0) atTop atTop := tendsto_natCast_atTop_iff.mp hiR
  have hpow : Tendsto (fun N => (g / f) ^ ((x N).1 0)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hg hf).le ((div_lt_one hf).mpr hfg)).comp hi
  have hlow : ∀ᶠ N in atTop,
      1 - (g / f) ^ ((x N).1 0) ≤ fixationProb (constFitness ![f, g, h]) N 0 (x N) := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have h1 := moranFixation_le_fixationProb_const hc hN (k := 0) (l := 1)
      (by intro m hm; fin_cases m <;> simp [hgh.le] at hm ⊢) (x N)
    have h2 := one_sub_pow_le_moranFixation (r := f / g) ((one_lt_div hg).mpr hfg) hN ((x N).1 0)
    rw [inv_div] at h2
    exact h2.trans h1
  have hA : Tendsto (fun N => fixationProb (constFitness ![f, g, h]) N 0 (x N)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N => 1 - (g / f) ^ ((x N).1 0)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow
      (Eventually.of_forall fun N => fixationProb_le_one (positiveFitness_const hc) 0 (x N))
  have hsum : ∀ᶠ N in atTop, fixationProb (constFitness ![f, g, h]) N 0 (x N) +
      fixationProb (constFitness ![f, g, h]) N 1 (x N) +
      fixationProb (constFitness ![f, g, h]) N 2 (x N) = 1 := by
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact sum_fixationProb (positiveFitness_const hc) hN (x N)
  have h1A : Tendsto (fun N => 1 - fixationProb (constFitness ![f, g, h]) N 0 (x N)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA
  refine ⟨hA, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1A
      (Eventually.of_forall fun N => fixationProb_nonneg (positiveFitness_const hc) 1 (x N)) ?_
    filter_upwards [hsum] with N hN
    linarith [fixationProb_nonneg (positiveFitness_const hc) 2 (x N)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1A
      (Eventually.of_forall fun N => fixationProb_nonneg (positiveFitness_const hc) 2 (x N)) ?_
    filter_upwards [hsum] with N hN
    linarith [fixationProb_nonneg (positiveFitness_const hc) 1 (x N)]

/-! ### Pay-off fitnesses -/

/-- **Pay-off fitnesses of the three-strategy Moran process.** For a pay-off matrix `M` (`M k l`
is the reward of an individual of type `k` from an interaction with one of type `l`), a selection
intensity `w` and a population of `N` individuals, the fitness of type `k` at the counts `x` is
`1 - w + w ∑_l M k l (x l - δ_{kl}) / (N - 1)`, with `δ_{kl} = 1` if `l = k` and `0` otherwise:
for the types A, B and C (`k = 0, 1, 2`) at the state `(i, j)`, the fitnesses `f_{ij}`, `g_{ij}`
and `h_{ij}` of Ferreira and Neves's (16). Lean's division gives the value `1 - w` for `N = 1`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
(16). -/
noncomputable def payoffFitness (M : Matrix (Fin 3) (Fin 3) ℝ) (w : ℝ) (N : ℕ) :
    Fin 3 → (Fin 3 → ℕ) → ℝ :=
  fun k x => 1 - w + w * (∑ l, M k l * ((x l : ℝ) - if l = k then 1 else 0)) / ((N : ℝ) - 1)

/-- **Three-strategy Moran pay-off fitnesses are positive.** If all pay-offs `M k l` are positive
and `0 ≤ w ≤ 1`, the pay-off fitnesses satisfy `PositiveFitness (payoffFitness M w N) N`: every type
present in a mixed state has positive fitness.

Source: derived here. -/
theorem positiveFitness_payoff {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ k l, 0 < M k l) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : PositiveFitness (payoffFitness M w N) N := by
  intro x k l hkl hk hl
  have hkl' : x.1 k + x.1 l ≤ N :=
    calc x.1 k + x.1 l = ∑ m ∈ {k, l}, x.1 m := (sum_pair hkl).symm
      _ ≤ ∑ m, x.1 m := sum_le_sum_of_subset (subset_univ _)
      _ = N := x.2
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hQ : 0 < ∑ m, M k m * ((x.1 m : ℝ) - if m = k then 1 else 0) := by
    have hnn : ∀ m ∈ univ, 0 ≤ M k m * ((x.1 m : ℝ) - if m = k then 1 else 0) := by
      intro m _
      refine mul_nonneg (hM k m).le ?_
      split_ifs with hmk
      · subst hmk
        have : (1 : ℝ) ≤ x.1 m := by exact_mod_cast hk
        linarith
      · simp
    refine lt_of_lt_of_le ?_ (single_le_sum hnn (mem_univ l))
    have : (0 : ℝ) < x.1 l := by exact_mod_cast hl
    simpa [Ne.symm hkl] using mul_pos (hM k l) this
  simp only [payoffFitness]
  rcases hw0.eq_or_lt with hw | hw
  · subst hw; simp
  · have : 0 < w * (∑ m, M k m * ((x.1 m : ℝ) - if m = k then 1 else 0)) / ((N : ℝ) - 1) :=
      div_pos (mul_pos hw hQ) (by linarith)
    linarith

-- The chain depends on the fitness functions only through their values at the states.
theorem transition_congr {φ ψ : Fin 3 → (Fin 3 → ℕ) → ℝ} (h : ∀ x : State N, ∀ k, φ k x = ψ k x) :
    transition φ N = transition ψ N := by
  funext x y
  simp only [transition, moveProb, replaceProb, totalFitness, h x]

theorem fixationProb_congr {φ ψ : Fin 3 → (Fin 3 → ℕ) → ℝ}
    (h : ∀ x : State N, ∀ k, φ k x = ψ k x) : fixationProb φ N = fixationProb ψ N := by
  funext k x
  simp only [fixationProb, transition_congr h]

theorem fixationProb_payoff_of_const {M : Matrix (Fin 3) (Fin 3) ℝ} {w f g h : ℝ}
    (hc : ∀ x : State N, payoffFitness M w N 0 x = f ∧ payoffFitness M w N 1 x = g ∧
      payoffFitness M w N 2 x = h) :
    fixationProb (payoffFitness M w N) N = fixationProb (constFitness ![f, g, h]) N :=
  fixationProb_congr fun x k => by
    obtain ⟨h0, h1, h2⟩ := hc x
    fin_cases k
    · exact h0
    · exact h1
    · exact h2


/-! ### The bounds for the pay-off model -/

/-- **Fixation bounds of the three-strategy Moran process.** Let the pay-offs `M k l` be positive,
`0 ≤ w ≤ 1`, and let `φ = payoffFitness M w N` be the fitnesses (16) of a population of `N ≥ 1`
individuals of the types A, B, C (`0, 1, 2`); `x = (i, j, N - i - j)` is the state `(i, j)`,
`P = transition φ N` the chain, `fixationProb φ N t` the fixation probability of type `t` (`α`,
`β`, `γ` for `t = 0, 1, 2`), and `upProb φ N t`, `downProb φ N t` the probabilities `Z⁺`, `Z⁻`
that one step raises or lowers the count of type `t`. Then, for every type `t`:

1. *Well-posedness.* The first-step equations `u(x) = ∑_y P(x, y) u(y)` at the states `x` other
   than `vertex N t` in which `t` is present, with `u(vertex N t) = 1` and `u = 0` where `t` is
   absent, have the unique solution `fixationProb φ N t`; so do the equations at the states with
   all three types present, with the boundary values of `fixationProb φ N t` where a type is
   absent. On the edge where the third type `m` is absent, `fixationProb φ N t` is the fixation
   probability (`BirthDeathChain.fixationProb`) of the two-strategy Moran process of `t` and the
   other type `l`, whose up- and down-step probabilities are
   `i f / (i f + (N - i) g) · (N - i) / N` and `(N - i) g / (i f + (N - i) g) · i / N`, with
   `f`, `g` the fitnesses of `t`, `l` at the edge state with `i` individuals of type `t`. For
   every set `R` of states and every `x ∈ R`, some border points `b`, `b'` of `R`
   (`IsMeshInterior`) have `fixationProb φ N t b' ≤ fixationProb φ N t x ≤ fixationProb φ N t b`.
2. *Coupling bounds.* If a birth–death chain `(a, b)` on `{0, …, N}` with absorbing endpoints
   (`BirthDeathChain.IsAbsorbingChain`) has `a (x t) ≤ Z⁺(x)` and `Z⁻(x) ≤ b (x t)` whenever
   `0 < x t < N`, its fixation probability `π` satisfies `π (x t) ≤ fixationProb φ N t x`; if
   `Z⁺(x) ≤ a (x t)` and `b (x t) ≤ Z⁻(x)` instead, `fixationProb φ N t x ≤ π (x t)`. The chains
   `(lowUp, lowDown)` (`min Z⁺`, `max Z⁻` over the states with `x t = i`) and
   `(highUp, highDown)` (`max Z⁺`, `min Z⁻`) are such chains, so
   `π^low (x t) ≤ fixationProb φ N t x ≤ π^up (x t)` for every `N ≥ 1`; and among the states with
   the same count of type `t`, `Z⁺(x) ≤ Z⁺(y)` exactly when `Z⁻(y) ≤ Z⁻(x)`, so the extremizing
   states of `Z⁺` and `Z⁻` coincide.
3. *Constant fitnesses.* If the fitnesses `φ` are the constants `f > g > h > 0` at every state,
   then `(1 - (f/g)^{-i}) / (1 - (f/g)^{-N}) ≤ α ≤ (1 - (f/h)^{-i}) / (1 - (f/h)^{-N})`,
   `(1 - (g/f)^{-j}) / (1 - (g/f)^{-N}) ≤ β ≤ (1 - (g/h)^{-j}) / (1 - (g/h)^{-N})` and
   `(1 - (h/f)^{-k}) / (1 - (h/f)^{-N}) ≤ γ ≤ (1 - (h/g)^{-k}) / (1 - (h/g)^{-N})` with
   `k = N - i - j`; and if they are these constants for all large `N`, then along states whose
   fraction of A individuals tends to `a > 0`, `α → 1` (and `β, γ → 0`) as `N → ∞`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Proposition 1 and Theorem 1 (well-posedness, maximum principle, for connected regions), (25)–(26),
Theorems 2–3 (coupling bounds, under the further no-crossing conditions (29), (33), which are not
needed here), Theorem 5 (for large enough `N`; here for every `N ≥ 1`), Proposition 2, Theorem 4
and Corollary 1. -/
theorem fixationProb_coupling_bounds {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ k l, 0 < M k l)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ N : ℕ, N ≠ 0 → ∀ t : Fin 3,
      (∀ u : State N → ℝ, ((∀ x, x ≠ vertex N t → 0 < x.1 t →
          u x = ∑ y, transition (payoffFitness M w N) N x y * u y) ∧ u (vertex N t) = 1 ∧
          ∀ x : State N, x.1 t = 0 → u x = 0) ↔ u = fixationProb (payoffFitness M w N) N t) ∧
      (∀ u : State N → ℝ, ((∀ x : State N, (∀ m, 0 < x.1 m) →
          u x = ∑ y, transition (payoffFitness M w N) N x y * u y) ∧
          ∀ x : State N, (∃ m, x.1 m = 0) → u x = fixationProb (payoffFitness M w N) N t x) ↔
        u = fixationProb (payoffFitness M w N) N t) ∧
      (∀ l m : Fin 3, l ≠ t → m ≠ t → m ≠ l →
        (∀ x : State N, x.1 m = 0 → fixationProb (payoffFitness M w N) N t x =
          BirthDeathChain.fixationProb
            (fun i => upProb (payoffFitness M w N) N t (edgeState N t l i))
            (fun i => downProb (payoffFitness M w N) N t (edgeState N t l i)) N (x.1 t)) ∧
        ∀ i ≤ N, upProb (payoffFitness M w N) N t (edgeState N t l i) =
            i * payoffFitness M w N t (edgeState N t l i) /
              (i * payoffFitness M w N t (edgeState N t l i) +
                ((N : ℝ) - i) * payoffFitness M w N l (edgeState N t l i)) * (((N : ℝ) - i) / N) ∧
          downProb (payoffFitness M w N) N t (edgeState N t l i) =
            ((N : ℝ) - i) * payoffFitness M w N l (edgeState N t l i) /
              (i * payoffFitness M w N t (edgeState N t l i) +
                ((N : ℝ) - i) * payoffFitness M w N l (edgeState N t l i)) * ((i : ℝ) / N)) ∧
      (∀ R : Set (State N), ∀ x ∈ R,
        (∃ b ∈ R, ¬ IsMeshInterior R b ∧
          fixationProb (payoffFitness M w N) N t x ≤ fixationProb (payoffFitness M w N) N t b) ∧
        ∃ b ∈ R, ¬ IsMeshInterior R b ∧
          fixationProb (payoffFitness M w N) N t b ≤ fixationProb (payoffFitness M w N) N t x)) ∧
    (∀ N : ℕ, N ≠ 0 → ∀ t : Fin 3,
      (∀ a b : ℕ → ℝ, BirthDeathChain.IsAbsorbingChain a b N →
        ((∀ x : State N, 0 < x.1 t → x.1 t < N → a (x.1 t) ≤ upProb (payoffFitness M w N) N t x ∧
            downProb (payoffFitness M w N) N t x ≤ b (x.1 t)) →
          ∀ x : State N, BirthDeathChain.fixationProb a b N (x.1 t) ≤
            fixationProb (payoffFitness M w N) N t x) ∧
        ((∀ x : State N, 0 < x.1 t → x.1 t < N → upProb (payoffFitness M w N) N t x ≤ a (x.1 t) ∧
            b (x.1 t) ≤ downProb (payoffFitness M w N) N t x) →
          ∀ x : State N, fixationProb (payoffFitness M w N) N t x ≤
            BirthDeathChain.fixationProb a b N (x.1 t))) ∧
      BirthDeathChain.IsAbsorbingChain (lowUp (payoffFitness M w N) N t)
        (lowDown (payoffFitness M w N) N t) N ∧
      BirthDeathChain.IsAbsorbingChain (highUp (payoffFitness M w N) N t)
        (highDown (payoffFitness M w N) N t) N ∧
      (∀ x : State N, BirthDeathChain.fixationProb (lowUp (payoffFitness M w N) N t)
          (lowDown (payoffFitness M w N) N t) N (x.1 t) ≤ fixationProb (payoffFitness M w N) N t x ∧
        fixationProb (payoffFitness M w N) N t x ≤ BirthDeathChain.fixationProb
          (highUp (payoffFitness M w N) N t) (highDown (payoffFitness M w N) N t) N (x.1 t)) ∧
      ∀ x y : State N, x.1 t = y.1 t → (upProb (payoffFitness M w N) N t x ≤
          upProb (payoffFitness M w N) N t y ↔
        downProb (payoffFitness M w N) N t y ≤ downProb (payoffFitness M w N) N t x)) ∧
    ∀ f g h : ℝ, 0 < h → h < g → g < f →
      (∀ N : ℕ, N ≠ 0 → (∀ x : State N, payoffFitness M w N 0 x = f ∧
          payoffFitness M w N 1 x = g ∧ payoffFitness M w N 2 x = h) → ∀ x : State N,
        ((1 - (f / g) ^ (-(x.1 0 : ℤ))) / (1 - (f / g) ^ (-(N : ℤ))) ≤
            fixationProb (payoffFitness M w N) N 0 x ∧
          fixationProb (payoffFitness M w N) N 0 x ≤
            (1 - (f / h) ^ (-(x.1 0 : ℤ))) / (1 - (f / h) ^ (-(N : ℤ)))) ∧
        ((1 - (g / f) ^ (-(x.1 1 : ℤ))) / (1 - (g / f) ^ (-(N : ℤ))) ≤
            fixationProb (payoffFitness M w N) N 1 x ∧
          fixationProb (payoffFitness M w N) N 1 x ≤
            (1 - (g / h) ^ (-(x.1 1 : ℤ))) / (1 - (g / h) ^ (-(N : ℤ)))) ∧
        ((1 - (h / f) ^ (-(x.1 2 : ℤ))) / (1 - (h / f) ^ (-(N : ℤ))) ≤
            fixationProb (payoffFitness M w N) N 2 x ∧
          fixationProb (payoffFitness M w N) N 2 x ≤
            (1 - (h / g) ^ (-(x.1 2 : ℤ))) / (1 - (h / g) ^ (-(N : ℤ))))) ∧
      ((∀ᶠ N in atTop, ∀ x : State N, payoffFitness M w N 0 x = f ∧
          payoffFitness M w N 1 x = g ∧ payoffFitness M w N 2 x = h) →
        ∀ a : ℝ, 0 < a → ∀ x : (N : ℕ) → State N,
          Tendsto (fun N : ℕ => ((x N).1 0 : ℝ) / N) atTop (𝓝 a) →
          Tendsto (fun N => fixationProb (payoffFitness M w N) N 0 (x N)) atTop (𝓝 1) ∧
            Tendsto (fun N => fixationProb (payoffFitness M w N) N 1 (x N)) atTop (𝓝 0) ∧
            Tendsto (fun N => fixationProb (payoffFitness M w N) N 2 (x N)) atTop (𝓝 0)) := by
  have hφ : ∀ N, PositiveFitness (payoffFitness M w N) N := fun N =>
    positiveFitness_payoff hM hw0 hw1
  refine ⟨fun N hN t => ⟨fun u => ⟨fun hu => ?_, ?_⟩, fun u => ⟨fun hu => ?_, ?_⟩,
      fun l m hlt hmt hml => ⟨fun x hx =>
        fixationProb_eq_of_edge (hφ N) hN (Ne.symm hlt) hmt hml hx,
        fun i hi => ⟨upProb_edgeState (Ne.symm hlt) hi,
          downProb_edgeState (hφ N) (Ne.symm hlt) hi⟩⟩,
      fun R x hx => ⟨exists_border_le (hφ N) R (fun y _ _ => fixationProb_eq_sum (hφ N) t y) hx,
        exists_border_ge (hφ N) R (fun y _ _ => fixationProb_eq_sum (hφ N) t y) hx⟩⟩,
    fun N hN t => ⟨fun a b hab => ⟨fun hc => bdFixationProb_le_fixationProb (hφ N) hN t hab hc,
        fun hc => fixationProb_le_bdFixationProb (hφ N) hN t hab hc⟩,
      (isAbsorbingChain_comparison (hφ N) t).1, (isAbsorbingChain_comparison (hφ N) t).2,
      comparison_bounds (hφ N) hN t, fun x y hxy => upProb_le_upProb_iff (hφ N) hxy⟩,
    fun f g h hh hgh hfg => ⟨fun N hN hc x => ?_, fun hc a ha x hx => ?_⟩⟩
  · obtain ⟨u', -, hu'⟩ := existsUnique_fixationProb (hφ N) hN t
    exact (hu' u hu).trans (hu' _ ⟨fun x _ _ => fixationProb_eq_sum (hφ N) t x,
      fixationProb_vertex_self (hφ N) t, fun x hx => fixationProb_of_absent hN hx⟩).symm
  · rintro rfl
    exact ⟨fun x _ _ => fixationProb_eq_sum (hφ N) t x, fixationProb_vertex_self (hφ N) t,
      fun x hx => fixationProb_of_absent hN hx⟩
  · exact eq_fixationProb_of_boundary (hφ N) t hu.1 hu.2
  · rintro rfl
    exact ⟨fun x _ => fixationProb_eq_sum (hφ N) t x, fun _ _ => rfl⟩
  · rw [fixationProb_payoff_of_const hc]
    exact fixationProb_bounds_const hh hgh hfg hN x
  · have hev : ∀ᶠ N in atTop, ∀ t, fixationProb (payoffFitness M w N) N t (x N) =
        fixationProb (constFitness ![f, g, h]) N t (x N) := by
      filter_upwards [hc] with N hN t
      rw [fixationProb_payoff_of_const hN]
    obtain ⟨h0, h1, h2⟩ := tendsto_fixationProb_const hh hgh hfg ha x hx
    refine ⟨h0.congr' ?_, h1.congr' ?_, h2.congr' ?_⟩ <;>
      filter_upwards [hev] with N hN <;> exact (hN _).symm


end Domains.Biology.Ecology.ThreeStrategyMoran
