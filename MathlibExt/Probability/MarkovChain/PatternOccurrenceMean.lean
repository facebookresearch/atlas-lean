/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Mean number of occurrences in a stationary Markov chain

Each possible start has the same marginal word law by stationarity. Summing its
match indicator over all starts gives the exact mean, without requiring the
indicators at overlapping starts to be independent.
-/

namespace WantedExt.Biology.ComputationalBiology.PatternOccurrenceMomentsWanted

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `O_n(H)(w)`: the number of positions `i` with `i + m ≤ n` at which the word `w` of length `n`
reads `H`. -/
def occurrences {n m : ℕ} (H : Fin m → V) (w : Fin n → V) : ℕ :=
  ((Finset.range (n + 1 - m)).filter fun i =>
    ∀ j : Fin m, ∀ hj : i + j < n, w ⟨i + j, hj⟩ = H j).card

/-- `(π, P)` is a **stationary Markov chain** on `V`: `P` is a row-stochastic matrix and `π` a
probability vector with `π P = π`. -/
structure IsStationaryChain (π : V → ℝ) (P : V → V → ℝ) : Prop where
  /-- The transition matrix is row stochastic: its entries are nonnegative and each row sums to `1`
  (`Matrix.mem_rowStochastic_iff_sum`). -/
  stochastic : Matrix.of P ∈ Matrix.rowStochastic ℝ V
  /-- The initial law is nonnegative. -/
  pi_nonneg : ∀ a, 0 ≤ π a
  /-- The initial law has total mass `1`. -/
  pi_sum : ∑ a, π a = 1
  /-- The initial law is stationary. -/
  stationary : ∀ b, ∑ a, π a * P a b = π b

/-- **Chain weight of a word.** `π(w_0) ∏_{i + 1 < n} P(w_i, w_{i+1})` for a word `w` of length
`n ≥ 1`, and `1` for the empty word, for any real weights `π` and `P`. When `π` is a probability
vector and `P` a stochastic matrix (as under `IsStationaryChain π P`), it is the probability of
`w` under the chain started from `π`. -/
def markovProb (π : V → ℝ) (P : V → V → ℝ) : ∀ {n : ℕ}, (Fin n → V) → ℝ
  | 0, _ => 1
  | _ + 1, w => π (w 0) * ∏ i : Fin _, P (w i.castSucc) (w i.succ)

end

variable {V : Type*} {π : V → ℝ} {P : V → V → ℝ}

private theorem markovProb_succ {k : ℕ} (w : Fin (k + 1) → V) :
    markovProb π P w = π (w 0) * ∏ j : Fin k, P (w j.castSucc) (w j.succ) := rfl

private theorem markovProb_cons {k : ℕ} (a : V) (w : Fin (k + 1) → V) :
    markovProb π P (Fin.cons a w) =
      π a * P a (w 0) * ∏ j : Fin k, P (w j.castSucc) (w j.succ) := by
  rw [markovProb_succ, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ, mul_assoc]

private theorem markovProb_snoc {k : ℕ} (a : V) (w : Fin (k + 1) → V) :
    markovProb π P (Fin.snoc w a) = markovProb π P w * P (w (Fin.last k)) a := by
  have hzero : (Fin.snoc w a : Fin (k + 2) → V) 0 = w 0 := by
    simpa only [Fin.castSucc_zero] using
      Fin.snoc_castSucc (α := fun _ => V) a w (0 : Fin (k + 1))
  rw [markovProb_succ, markovProb_succ, Fin.prod_univ_castSucc]
  simp only [hzero, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, mul_assoc]

variable [Fintype V] [DecidableEq V]

-- Marginalizing over the first letter uses stationarity of the initial law.
private theorem sum_markov_tail {k : ℕ} (hc : IsStationaryChain π P)
    (f : (Fin (k + 1) → V) → ℝ) :
    ∑ w : Fin (k + 2) → V, markovProb π P w * f (fun j => w j.succ) =
      ∑ w : Fin (k + 1) → V, markovProb π P w * f w := by
  calc
    _ = ∑ aw : V × (Fin (k + 1) → V), markovProb π P (Fin.cons aw.1 aw.2) * f aw.2 := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 2) => V)) _ _ ?_
      rintro ⟨a, w⟩
      change _ = markovProb π P (Fin.cons a w) *
        f (fun j => (Fin.cons a w : Fin (k + 2) → V) j.succ)
      simp only [Fin.cons_succ]
    _ = ∑ a : V, ∑ w : Fin (k + 1) → V, markovProb π P (Fin.cons a w) * f w :=
      Fintype.sum_prod_type _
    _ = ∑ w : Fin (k + 1) → V, ∑ a : V, markovProb π P (Fin.cons a w) * f w :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [markovProb_cons, ← Finset.sum_mul, hc.stationary]
      rw [markovProb_succ]

-- Marginalizing over the last letter uses the sum of the final transition row.
private theorem sum_markov_init {k : ℕ} (hc : IsStationaryChain π P)
    (f : (Fin (k + 1) → V) → ℝ) :
    ∑ w : Fin (k + 2) → V, markovProb π P w * f (fun j => w j.castSucc) =
      ∑ w : Fin (k + 1) → V, markovProb π P w * f w := by
  calc
    _ = ∑ aw : V × (Fin (k + 1) → V), markovProb π P (Fin.snoc aw.2 aw.1) * f aw.2 := by
      symm
      refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 2) => V)) _ _ ?_
      rintro ⟨a, w⟩
      change _ = markovProb π P (Fin.snoc w a) *
        f (fun j => (Fin.snoc w a : Fin (k + 2) → V) j.castSucc)
      simp only [Fin.snoc_castSucc]
    _ = ∑ a : V, ∑ w : Fin (k + 1) → V, markovProb π P (Fin.snoc w a) * f w :=
      Fintype.sum_prod_type _
    _ = ∑ w : Fin (k + 1) → V, ∑ a : V, markovProb π P (Fin.snoc w a) * f w :=
      Finset.sum_comm
    _ = _ := by
      have hrow (b : V) : ∑ a, P b a = 1 := Matrix.sum_row_of_mem_rowStochastic hc.stochastic b
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [markovProb_snoc, ← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]

private def window {n m : ℕ} (w : Fin n → V) (i : ℕ) (hi : i + m ≤ n) : Fin m → V :=
  fun j => w ⟨i + j, by have := j.isLt; omega⟩

-- Trim the head if the start is positive, or the last letter if the start is zero.
private theorem sum_markov_window {m : ℕ} (hm : 1 ≤ m) (hc : IsStationaryChain π P)
    (H : Fin m → V) {n : ℕ} (i : ℕ) (hi : i + m ≤ n) :
    (∑ w : Fin n → V, markovProb π P w * (if window w i hi = H then 1 else 0)) =
      markovProb π P H := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n + 1
    · subst m
      have hi0 : i = 0 := by omega
      subst i
      have hw (w : Fin (n + 1) → V) : window w 0 hi = w := by
        funext j
        simp [window]
      simp [hw]
    · cases n with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          have hk : 0 + m ≤ k + 1 := by omega
          have hw (w : Fin (k + 2) → V) :
              window w 0 hi = window (fun j => w j.castSucc) 0 hk := rfl
          simp_rw [hw]
          rw [sum_markov_init hc (fun w => if window w 0 hk = H then 1 else 0)]
          exact ih 0 hk
        | succ i =>
          have hk : i + m ≤ k + 1 := by omega
          have hw (w : Fin (k + 2) → V) :
              window w (i + 1) hi = window (fun j => w j.succ) i hk := by
            funext j
            unfold window
            apply congrArg w
            apply Fin.ext
            change i + 1 + (j : ℕ) = i + (j : ℕ) + 1
            omega
          simp_rw [hw]
          rw [sum_markov_tail hc (fun w => if window w i hk = H then 1 else 0)]
          exact ih i hk

/-- **Exact mean in a stationary Markov text** (Régnier and Szpankowski 1998, Theorem 2.2 (i),
equation (13)): for a stationary Markov chain `(π, P)` on a finite alphabet, a pattern `H` of
length `m ≥ 1` and `n ≥ m`,
`∑_{w} P(w) O_n(H)(w) = P(H) (n - m + 1)` with `P(H) = π(h_1) ∏_{j < m} P(h_j, h_{j+1})`.

Source: Régnier and Szpankowski (1998), Theorem 2.2 (i). -/
public theorem expected_occurrences_markov (π : V → ℝ) (P : V → V → ℝ)
    (hc : IsStationaryChain π P) (m : ℕ) (hm : 1 ≤ m) (H : Fin m → V) (n : ℕ) (hn : m ≤ n) :
    ∑ w : Fin n → V, markovProb π P w * occurrences H w = markovProb π P H * (n - m + 1) := by
  classical
  have hcount (w : Fin n → V) : (occurrences H w : ℝ) =
      ∑ i ∈ Finset.range (n + 1 - m),
        if ∀ j : Fin m, ∀ hj : i + j < n, w ⟨i + j, hj⟩ = H j then 1 else 0 := by
    delta occurrences
    simp
  conv_lhs =>
    enter [2, w]
    rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range (n + 1 - m), markovProb π P H := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi' : i + m ≤ n := by omega
      have hmatch (w : Fin n → V) :
          (∀ j : Fin m, ∀ hj : i + j < n, w ⟨i + j, hj⟩ = H j) ↔ window w i hi' = H := by
        constructor
        · intro h
          funext j
          exact h j _
        · intro h j hj
          exact congrFun h j
      simp_rw [hmatch]
      exact sum_markov_window hm hc H i hi'
    _ = _ := by
      have hcast : ((n + 1 - m : ℕ) : ℝ) = n - m + 1 := by
        rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add, Nat.cast_one, add_sub_right_comm]
      simp [hcast, mul_comm]

end WantedExt.Biology.ComputationalBiology.PatternOccurrenceMomentsWanted
