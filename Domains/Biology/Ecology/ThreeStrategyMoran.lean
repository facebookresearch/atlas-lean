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

MODULE DOC PLACEHOLDER
-/

@[expose] public section

open Finset Filter Topology

namespace Domains.Biology.Ecology.ThreeStrategyMoran

open MathlibExt.Probability

/-- **States of the three-strategy Moran process.** For a population of `N` individuals of the
types `0`, `1` and `2` (A, B and C), the count vectors `x : Fin 3 → ℕ` with
`x 0 + x 1 + x 2 = N`: the state `(i, j)` of `Λ_N = {(i, j) : i + j ≤ N}`, with `i` individuals
of type A, `j` of type B and `N - i - j` of type C, is `x = (i, j, N - i - j)`. -/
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
`S(x) = 0` or `N = 0`. -/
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

/-- **Transition matrix of the three-strategy Moran process.** On the states `State N`, an
offspring of type `k` replaces an individual of type `l ≠ k` with probability
`replaceProb φ N x k l`, and the counts stay as they are with the remaining probability
`1 - ∑_{k ≠ l} replaceProb φ N x k l`. -/
noncomputable def transition : Matrix (State N) (State N) ℝ := fun x y =>
  (if y = x then 1 - moveProb φ N x else 0) +
    ∑ k, ∑ l ∈ univ.erase k, if (y : Fin 3 → ℕ) = replace x k l then replaceProb φ N x k l else 0

/-- **Monomorphic states of the three-strategy Moran process.** The state `vertex N k` in which
all `N` individuals have type `k`. -/
def vertex (k : Fin 3) : State N := ⟨Pi.single k N, by simp⟩

/-- **Fixation probabilities of the three-strategy Moran process.** The limit as `n → ∞` of the
probability `Pⁿ(x, vertex N k)` that the chain `P = transition φ N` started at `x` is at the
monomorphic state of type `k` after `n` steps, as a limit of Lean's `limUnder` (which takes a junk
value when the limit does not exist). When `P` is a stochastic matrix, the state `vertex N k`
absorbs and the limit exists (`fixationProb_tendsto`), so `fixationProb φ N k x` is the probability
that type `k` fixes, starting from `x`: `α`, `β` and `γ` for `k = 0, 1, 2`. -/
noncomputable def fixationProb (k : Fin 3) (x : State N) : ℝ :=
  limUnder atTop fun n => (transition φ N ^ n) x (vertex N k)

/-- **Up- and down-step probabilities of a type count.** `upProb φ N k x = ∑_{l ≠ k} p^{kl}(x)` is
the probability that one step raises the number of individuals of type `k`, from counts `x`; for
`k = 0` it is `Z⁺ = p^{AB} + p^{AC}`. -/
noncomputable def upProb (k : Fin 3) (x : Fin 3 → ℕ) : ℝ :=
  ∑ l ∈ univ.erase k, replaceProb φ N x k l

/-- **Down-step probability of a type count.** `downProb φ N k x = ∑_{l ≠ k} p^{lk}(x)` is the
probability that one step lowers the number of individuals of type `k`, from counts `x`; for
`k = 0` it is `Z⁻ = p^{BA} + p^{CA}`. -/
noncomputable def downProb (k : Fin 3) (x : Fin 3 → ℕ) : ℝ :=
  ∑ l ∈ univ.erase k, replaceProb φ N x l k

/-- **Positive fitnesses in mixed populations.** The fitness functions `φ` are positive for every
type present in a state of `N` individuals in which at least two types are present. -/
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

/-- **One step of the three-strategy Moran process.** For every function `u` of the states,
`∑_y P(x, y) u(y) = u(x) + ∑_{k ≠ l} p^{kl}(x) (u(x_{k ← l}) - u(x))`, where `x_{k ← l}` is the
state after an offspring of type `k` replaces an individual of type `l` and
`P = transition φ N`.

Source: derived here. -/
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

/-- **Up- and down-step probabilities as transition probabilities.** The probability under
`transition φ N` that one step from `x` raises the count of type `k` by one is
`upProb φ N k x`.

Source: derived here. -/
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

/-- **Down-step probability as a transition probability.** The probability under
`transition φ N` that one step from `x` lowers the count of type `k` by one is
`downProb φ N k x`.

Source: derived here. -/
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

/-- **Monomorphic states absorb.** For every type `k`, `transition φ N` stays at `vertex N k`
with probability `1`.

Source: derived here. -/
theorem transition_vertex_vertex (k : Fin 3) :
    transition φ N (vertex N k) (vertex N k) = 1 := by
  have hW : moveProb φ N (vertex N k) = 0 :=
    sum_eq_zero fun m _ => sum_eq_zero fun l hl =>
      replaceProb_eq_zero_of_not_mixed (not_mixed_vertex k) (Ne.symm (ne_of_mem_erase hl))
  simp only [transition, ite_true, hW, sub_zero]
  rw [add_eq_left]
  refine sum_eq_zero fun m _ => sum_eq_zero fun l hl => ?_
  rw [ite_eq_right (fun h => replace_ne _ (Ne.symm (ne_of_mem_erase hl)) h.symm)]

/-- **Every type present can fix.** If `PositiveFitness φ N` holds and `N ≠ 0`, then from every
state `x` with `x k > 0` the chain `transition φ N` reaches `vertex N k` with positive
probability: `Pⁿ(x, vertex N k) > 0` for some `n`.

Source: derived here: offspring of type `k` replace the other individuals one at a time. -/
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

/-- **Fixation probabilities are limits.** If `PositiveFitness φ N` holds, then for every type `k`
and state `x`, `Pⁿ(x, vertex N k)` tends to `fixationProb φ N k x` as `n → ∞`, where
`P = transition φ N`.

Source: derived here, from `Matrix.tendsto_pow_apply_of_absorbing`. -/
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

/-- **An absent type never fixes.** If `N ≠ 0` and type `k` is absent from `x`, then
`fixationProb φ N k x = 0`.

Source: derived here: the chain never creates an individual of an absent type. -/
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

/-- **Uniqueness of the fixation probabilities.** Let `PositiveFitness φ N` hold, `N ≠ 0`, and
let `k` be a type. The linear system `u(x) = ∑_y P(x, y) u(y)` at every state `x` other than
`vertex N k` in which type `k` is present, with `u(vertex N k) = 1` and `u(x) = 0` wherever type `k`
is absent, has exactly one solution `u`, the fixation probability `fixationProb φ N k` of
type `k`; here `P = transition φ N`.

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

/-- **Uniqueness from the boundary values.** Let `PositiveFitness φ N` hold. If
`u(x) = ∑_y P(x, y) u(y)` at every state `x` in which all three types are present, and `u` equals
the fixation probability `fixationProb φ N k` of type `k` at every state in which some type is
absent, then `u = fixationProb φ N k`; here `P = transition φ N`.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Theorem 1, for the interior equations (23) with the boundary conditions (24)–(26); derived here
from `Matrix.eq_of_harmonic`. -/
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

/-- **Interior points of a region of the three-strategy mesh.** A state `x` is an interior point
of a set `R` of states when all three types are present in `x` and each of its six neighbours on
the mesh `Λ_N`, the states `x_{k ← l}` (`k ≠ l`) reached when an offspring of type `k` replaces an
individual of type `l`, lies in `R`; the other states of `R` are its border points. -/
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

/-- **Minimum principle for the three-strategy Moran process.** Under the hypotheses of
`exists_border_le`, for every `x ∈ R` some border point `b` of `R` has `u(b) ≤ u(x)`: the minimum of
`u` on a nonempty `R` is attained at a border point.

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Proposition 1; derived here from `exists_border_le` applied to `-u`. -/
theorem exists_border_ge (hφ : PositiveFitness φ N) (R : Set (State N)) {u : State N → ℝ}
    (hu : ∀ x ∈ R, IsMeshInterior R x → u x = ∑ y, transition φ N x y * u y) {x : State N}
    (hx : x ∈ R) : ∃ b ∈ R, ¬ IsMeshInterior R b ∧ u b ≤ u x := by
  obtain ⟨b, hb, hbi, hle⟩ := exists_border_le hφ R (u := fun y => -u y) (fun y hy hyi => by
    simp only [mul_neg, sum_neg_distrib, neg_inj]
    exact hu y hy hyi) hx
  exact ⟨b, hb, hbi, by linarith⟩

/-- **The three fixation probabilities add up to one.** If `PositiveFitness φ N` holds and
`N ≠ 0`, then `fixationProb φ N 0 x + fixationProb φ N 1 x + fixationProb φ N 2 x = 1` at every
state `x`: one of the three types fixes with probability one.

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

/-- **The extremizing states of `Z⁺` and `Z⁻` coincide.** If `PositiveFitness φ N` holds, then for
two states `x`, `y` with the same number of individuals of type `k`,
`upProb φ N k x ≤ upProb φ N k y` exactly when `downProb φ N k y ≤ downProb φ N k x`. So, among
the states with a given count of type `k`, the states minimizing `Z⁺` are those maximizing `Z⁻`,
and the states maximizing `Z⁺` are those minimizing `Z⁻`.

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
`⨅` over an empty index is `0` in `ℝ`). -/
noncomputable def lowUp (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨅ x : {x : State N // x.1 k = i}, upProb φ N k x

/-- **Down-steps of the lower comparison chain.** For a type `k` and `i ∈ ℕ`, `lowDown φ N k i` is
the maximum of `downProb φ N k x` over the states `x` with `x k = i` (for `k = 0`:
`b_i^low = max_j Z⁻_{ij}`), and `0` when there is no such state. -/
noncomputable def lowDown (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨆ x : {x : State N // x.1 k = i}, downProb φ N k x

/-- **Up-steps of the upper comparison chain.** For a type `k` and `i ∈ ℕ`, `highUp φ N k i` is
the maximum of `upProb φ N k x` over the states `x` with `x k = i` (for `k = 0`:
`a_i^up = max_j Z⁺_{ij}`), and `0` when there is no such state. -/
noncomputable def highUp (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (N : ℕ) (k : Fin 3) (i : ℕ) : ℝ :=
  ⨆ x : {x : State N // x.1 k = i}, upProb φ N k x

/-- **Down-steps of the upper comparison chain.** For a type `k` and `i ∈ ℕ`, `highDown φ N k i`
is the minimum of `downProb φ N k x` over the states `x` with `x k = i` (for `k = 0`:
`b_i^up = min_j Z⁻_{ij}`), and `0` when there is no such state. -/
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

/-- **The extremizing states of the comparison chains.** If `PositiveFitness φ N` holds and
`i ≤ N`, then one state `x` with `x k = i` attains both `lowUp φ N k i` (the minimum of `Z⁺`) and
`lowDown φ N k i` (the maximum of `Z⁻`), and one state `y` with `y k = i` attains both
`highUp φ N k i` (the maximum of `Z⁺`) and `highDown φ N k i` (the minimum of `Z⁻`).

Source: E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552),
Proposition 2; derived here from `upProb_le_upProb_iff`. -/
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

/-- **The comparison chains are birth–death chains.** If `PositiveFitness φ N` holds, then for
every type `k` both `(lowUp φ N k, lowDown φ N k)` and `(highUp φ N k, highDown φ N k)`
satisfy `BirthDeathChain.IsAbsorbingChain`: they are birth–death chains on `{0, …, N}` with
absorbing endpoints.

Source: derived here, from `exists_extremizers` (E. M. Ferreira and A. G. M. Neves, J. Math.
Biol. 81 (2020), 277–314, arXiv:1811.09552, (40), (41) and Proposition 2). -/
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

/-- **Birth–death bounds from the extreme up- and down-step probabilities.** If
`PositiveFitness φ N` holds and `N ≠ 0`, then for every type `k` and state `x`,
`π^low (x k) ≤ fixationProb φ N k x ≤ π^up (x k)`, where `π^low` and `π^up` are the fixation
probabilities (`BirthDeathChain.fixationProb`) of the comparison chains
`(lowUp φ N k, lowDown φ N k)` and `(highUp φ N k, highDown φ N k)`. This holds for every
population size `N ≥ 1`.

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


end Domains.Biology.Ecology.ThreeStrategyMoran
