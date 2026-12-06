/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Robinson's iterative method: the bracket gap closes

Let `A : Matrix ι κ ℝ` be a finite real matrix game in which the row player maximizes and the
column player minimizes. The play predicates below record the simultaneous update from Definition 1
of J. Robinson, *An iterative method of solving a game*, Ann. of Math. (2) 54 (1951), 296–301.
They omit the initial condition `min U 0 = max V 0` of that definition; the theorem attributed to
Robinson supplies it separately. The update uses

* a column-indexed score vector `U t : κ → ℝ` (the payoff of each column against the rows
  played so far, together with an initial offset `U 0`),
* a row-indexed score vector `V t : ι → ℝ` (the payoff of each row against the columns played
  so far, together with an initial offset `V 0`),
* rows `r t` and columns `c t` such that `r t` maximizes `V t` and `c t` minimizes `U t`, with
  ties broken arbitrarily, and
* the simultaneous recursions `U (t + 1) j = U t j + A (r t) j` for each column `j` and
  `V (t + 1) i = V t i + A i (c t)` for each row `i`.

The quantity `V t (r t) - U t (c t) = max V t - min U t` is the *bracket gap*. Robinson's theorem
asserts that, when the initial bracket is closed (`min U 0 = max V 0`), the normalized gap
tends to zero; the companion file `MathlibExt.GameTheory.FictitiousPlay.Robinson` then
identifies the common limit of `min U t / t` and `max V t / t` with the value of the game.

This file bounds the bracket gap for plays satisfying the simultaneous update:

* `IsRobinsonPlayUpTo.gap_add_le`: the gap grows by at most `2 a` per step when all entries are
  bounded by `a`.
* `IsRobinsonPlayUpTo.le_add_of_row_used`, `IsRobinsonPlayUpTo.le_add_of_col_used`: played-action
  variants of Robinson's Lemma 2. If a row (column) is played in `[s, s + L]`, then at the endpoint
  its score is within `2 a L` of the maximum (minimum). Robinson uses eligible actions, which can
  include tied best responses that were never selected.
* `IsRobinsonPlayUpTo.gap_le_of_all_used`: a played-action variant of Robinson's Lemma 3. If every
  row and column is played in `[s, s + L]` and `max V 0 ≤ min U 0`, the endpoint gap is at most
  `4 a L`.
* `IsRobinsonPlayUpTo.gap_le_of_row_unused`, `IsRobinsonPlayUpTo.gap_le_of_col_unused`: the
  reduction step of Robinson's Lemma 4. If some row (column) is never played in `[s, s + L]`,
  shifting the scores by a constant gives a play on that interval for the smaller matrix with
  that row (column) deleted.
* `exists_gap_le_uniform`: Robinson's Lemma 4. For every `ε > 0` there is a time `T`, depending
  only on `ε`, an entry bound `a` and the size of the matrix, such that every play satisfying
  `max V 0 ≤ min U 0` has gap at most `ε t` at every time `t ≥ T`.
* `IsRobinsonPlay.eventually_gap_le`: the same statement for an infinite play.

The proof is by strong induction on the number of rows plus columns, as in Robinson's paper.
The finite-horizon predicate `IsRobinsonPlayUpTo` lets the induction use just the interval on
which an action is unused, without continuing the restricted play past its endpoint.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FictitiousPlay

open Finset

universe u

/-- The simultaneous update of Robinson's Definition 1 through time `H`, without a condition on
`U 0` or `V 0`. At each `t ≤ H`, `r t` maximizes `V t` and `c t` minimizes `U t`, with arbitrary
ties. For `t < H` both update from those choices: `U (t + 1) j = U t j + A (r t) j` for each
column `j`, and `V (t + 1) i = V t i + A i (c t)` for each row `i`. No update is required at
`t = H`. -/
structure IsRobinsonPlayUpTo {ι κ : Type*} (A : Matrix ι κ ℝ) (U : ℕ → κ → ℝ)
    (V : ℕ → ι → ℝ) (r : ℕ → ι) (c : ℕ → κ) (H : ℕ) : Prop where
  /-- At every time through `H`, the selected row maximizes the current row scores. -/
  row_best : ∀ t ≤ H, ∀ i, V t i ≤ V t (r t)
  /-- At every time through `H`, the selected column minimizes the current column scores. -/
  col_best : ∀ t ≤ H, ∀ j, U t (c t) ≤ U t j
  /-- Before `H`, add the selected row's payoff at each column to that column's score. -/
  U_succ : ∀ t < H, ∀ j, U (t + 1) j = U t j + A (r t) j
  /-- Before `H`, add the payoff of each row at the selected column to that row's score. -/
  V_succ : ∀ t < H, ∀ i, V (t + 1) i = V t i + A i (c t)

/-- The simultaneous update of Robinson's Definition 1 at every natural time `t`, without its
initial condition `min U 0 = max V 0`. The selected row `r t` maximizes `V t`, and the selected
column `c t` minimizes `U t`, with arbitrary ties. For every column `j` and row `i`, the next
scores are `U (t + 1) j = U t j + A (r t) j` and `V (t + 1) i = V t i + A i (c t)`.
Robinson's original theorem requires the initial condition separately. -/
structure IsRobinsonPlay {ι κ : Type*} (A : Matrix ι κ ℝ) (U : ℕ → κ → ℝ)
    (V : ℕ → ι → ℝ) (r : ℕ → ι) (c : ℕ → κ) : Prop where
  /-- The selected row maximizes the row scores at time `t`. -/
  row_best : ∀ t i, V t i ≤ V t (r t)
  /-- The selected column minimizes the column scores at time `t`. -/
  col_best : ∀ t j, U t (c t) ≤ U t j
  /-- Each column score increases by the payoff of the row selected at time `t` at that column. -/
  U_succ : ∀ t j, U (t + 1) j = U t j + A (r t) j
  /-- Each row score increases by the payoff of that row at the column selected at time `t`. -/
  V_succ : ∀ t i, V (t + 1) i = V t i + A i (c t)

section Basic

variable {ι κ : Type*} {A : Matrix ι κ ℝ} {U : ℕ → κ → ℝ} {V : ℕ → ι → ℝ} {r : ℕ → ι}
  {c : ℕ → κ} {H : ℕ} {a : ℝ}

theorem IsRobinsonPlay.upTo (h : IsRobinsonPlay A U V r c) (H : ℕ) :
    IsRobinsonPlayUpTo A U V r c H :=
  ⟨fun t _ => h.row_best t, fun t _ => h.col_best t, fun t _ => h.U_succ t,
    fun t _ => h.V_succ t⟩

namespace IsRobinsonPlayUpTo

theorem mono (h : IsRobinsonPlayUpTo A U V r c H) {H' : ℕ} (hH : H' ≤ H) :
    IsRobinsonPlayUpTo A U V r c H' :=
  ⟨fun t ht => h.row_best t (ht.trans hH), fun t ht => h.col_best t (ht.trans hH),
    fun t ht => h.U_succ t (ht.trans_le hH), fun t ht => h.V_succ t (ht.trans_le hH)⟩

/-- Closed form of the column scores. -/
theorem U_eq_add_sum (h : IsRobinsonPlayUpTo A U V r c H) {T : ℕ} (hT : T ≤ H) (j : κ) :
    U T j = U 0 j + ∑ u ∈ range T, A (r u) j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [h.U_succ T (by omega), ih (by omega), sum_range_succ]
    ring

/-- Closed form of the row scores. -/
theorem V_eq_add_sum (h : IsRobinsonPlayUpTo A U V r c H) {T : ℕ} (hT : T ≤ H) (i : ι) :
    V T i = V 0 i + ∑ u ∈ range T, A i (c u) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [h.V_succ T (by omega), ih (by omega), sum_range_succ]
    ring

/-- The column scores move by at most `a` per step. -/
theorem abs_U_sub_le (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    (t d : ℕ) (hd : t + d ≤ H) (j : κ) : |U (t + d) j - U t j| ≤ a * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, h.U_succ _ (by omega) j]
    have h₁ := ih (by omega)
    have h₂ := hA (r (t + d)) j
    calc |U (t + d) j + A (r (t + d)) j - U t j|
        = |(U (t + d) j - U t j) + A (r (t + d)) j| := by ring_nf
      _ ≤ |U (t + d) j - U t j| + |A (r (t + d)) j| := abs_add_le _ _
      _ ≤ a * d + a := add_le_add h₁ h₂
      _ = a * ↑(d + 1) := by push_cast; ring

/-- The row scores move by at most `a` per step. -/
theorem abs_V_sub_le (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    (t d : ℕ) (hd : t + d ≤ H) (i : ι) : |V (t + d) i - V t i| ≤ a * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, h.V_succ _ (by omega) i]
    have h₁ := ih (by omega)
    have h₂ := hA i (c (t + d))
    calc |V (t + d) i + A i (c (t + d)) - V t i|
        = |(V (t + d) i - V t i) + A i (c (t + d))| := by ring_nf
      _ ≤ |V (t + d) i - V t i| + |A i (c (t + d))| := abs_add_le _ _
      _ ≤ a * d + a := add_le_add h₁ h₂
      _ = a * ↑(d + 1) := by push_cast; ring

/-- The bracket gap grows by at most `2 a` per step. -/
theorem gap_add_le (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    (t d : ℕ) (hd : t + d ≤ H) :
    V (t + d) (r (t + d)) - U (t + d) (c (t + d)) ≤ V t (r t) - U t (c t) + 2 * a * d := by
  have hV := (abs_le.1 (h.abs_V_sub_le hA t d hd (r (t + d)))).2
  have hU := (abs_le.1 (h.abs_U_sub_le hA t d hd (c (t + d)))).1
  have hr := h.row_best t (by omega) (r (t + d))
  have hc := h.col_best t (by omega) (c (t + d))
  linarith

/-- **Played-row variant of Robinson's Lemma 2.** If row `i` is played in `[s, s + L]` and every
matrix entry has absolute value at most `a`, its score at the endpoint is within `2 a L` of the
maximal row score. -/
theorem le_add_of_row_used (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    {s L : ℕ} (hsL : s + L ≤ H) {i : ι} (hi : ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ r τ = i) :
    V (s + L) (r (s + L)) ≤ V (s + L) i + 2 * a * L := by
  obtain ⟨τ, hsτ, hτ, rfl⟩ := hi
  have ha : 0 ≤ a := (abs_nonneg _).trans (hA (r τ) (c τ))
  have he : s + L = τ + (s + L - τ) := by omega
  have hd : ((s + L - τ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : s + L - τ ≤ L)
  rw [he]
  have h₁ := (abs_le.1 (h.abs_V_sub_le hA τ (s + L - τ) (by omega) (r (τ + (s + L - τ))))).2
  have h₂ := (abs_le.1 (h.abs_V_sub_le hA τ (s + L - τ) (by omega) (r τ))).1
  have h₃ := h.row_best τ (by omega) (r (τ + (s + L - τ)))
  nlinarith

/-- **Played-column variant of Robinson's Lemma 2.** If column `j` is played in `[s, s + L]` and
every matrix entry has absolute value at most `a`, its score at the endpoint is within `2 a L` of
the minimal column score. -/
theorem le_add_of_col_used (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    {s L : ℕ} (hsL : s + L ≤ H) {j : κ} (hj : ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ c τ = j) :
    U (s + L) j ≤ U (s + L) (c (s + L)) + 2 * a * L := by
  obtain ⟨τ, hsτ, hτ, rfl⟩ := hj
  have ha : 0 ≤ a := (abs_nonneg _).trans (hA (r τ) (c τ))
  have he : s + L = τ + (s + L - τ) := by omega
  have hd : ((s + L - τ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : s + L - τ ≤ L)
  rw [he]
  have h₁ := (abs_le.1 (h.abs_U_sub_le hA τ (s + L - τ) (by omega) (c (τ + (s + L - τ))))).1
  have h₂ := (abs_le.1 (h.abs_U_sub_le hA τ (s + L - τ) (by omega) (c τ))).2
  have h₃ := h.col_best τ (by omega) (c (τ + (s + L - τ)))
  nlinarith

/-- The bilinear identity behind Robinson's Lemma 3: pairing the scores at time `T` with the
actions actually played before `T` cancels the accumulated payoffs. -/
theorem sum_V_sub_sum_U (h : IsRobinsonPlayUpTo A U V r c H) {T : ℕ} (hT : T ≤ H) :
    ∑ u ∈ range T, V T (r u) - ∑ u ∈ range T, U T (c u) =
      ∑ u ∈ range T, V 0 (r u) - ∑ u ∈ range T, U 0 (c u) := by
  simp_rw [h.V_eq_add_sum hT, h.U_eq_add_sum hT, sum_add_distrib]
  have hc : ∑ u ∈ range T, ∑ w ∈ range T, A (r w) (c u) =
      ∑ u ∈ range T, ∑ w ∈ range T, A (r u) (c w) := Finset.sum_comm
  rw [hc]
  ring

/-- **Played-action variant of Robinson's Lemma 3.** If every row and every column is played in
`[s, s + L]`, each entry has absolute value at most `a`, and `max V 0 ≤ min U 0`, then the gap
`max V (s + L) - min U (s + L)` is at most `4 a L`. -/
theorem gap_le_of_all_used (h : IsRobinsonPlayUpTo A U V r c H) (hA : ∀ i j, |A i j| ≤ a)
    (h0 : V 0 (r 0) ≤ U 0 (c 0)) {s L : ℕ} (hsL : s + L ≤ H)
    (hrow : ∀ i, ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ r τ = i)
    (hcol : ∀ j, ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ c τ = j) :
    V (s + L) (r (s + L)) - U (s + L) (c (s + L)) ≤ 4 * a * L := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hA (r 0) (c 0))
  rcases Nat.eq_zero_or_pos (s + L) with hT | hT
  · have hL : L = 0 := by omega
    rw [hT, hL]
    simp only [Nat.cast_zero, mul_zero]
    linarith
  set T := s + L with hTdef
  have hV : ∑ u ∈ range T, V T (r T) ≤ ∑ u ∈ range T, (V T (r u) + 2 * a * L) :=
    sum_le_sum fun u _ => h.le_add_of_row_used hA hsL (hrow (r u))
  have hU : ∑ u ∈ range T, U T (c u) ≤ ∑ u ∈ range T, (U T (c T) + 2 * a * L) :=
    sum_le_sum fun u _ => h.le_add_of_col_used hA hsL (hcol (c u))
  have hV0 : ∑ u ∈ range T, V 0 (r u) ≤ ∑ u ∈ range T, V 0 (r 0) :=
    sum_le_sum fun u _ => h.row_best 0 (Nat.zero_le _) (r u)
  have hU0 : ∑ u ∈ range T, U 0 (c 0) ≤ ∑ u ∈ range T, U 0 (c u) :=
    sum_le_sum fun u _ => h.col_best 0 (Nat.zero_le _) (c u)
  have hid := h.sum_V_sub_sum_U (T := T) hsL
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hV hU hV0 hU0
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have key : (T : ℝ) * (V T (r T) - U T (c T)) ≤ (T : ℝ) * (4 * a * L) := by
    nlinarith
  exact le_of_mul_le_mul_left key hTpos

/-- Exchanging the players and negating both scores turns a play for `A` through time `H`
into a play for `-Aᵀ` through the same time, with the same bracket gap. -/
theorem transpose (h : IsRobinsonPlayUpTo A U V r c H) :
    IsRobinsonPlayUpTo (-A.transpose) (fun t => -V t) (fun t => -U t) c r H where
  row_best t ht j := by simpa using h.col_best t ht j
  col_best t ht i := by simpa using h.row_best t ht i
  U_succ t ht i := by simp [h.V_succ t ht i]; ring
  V_succ t ht j := by simp [h.U_succ t ht j]; ring

/-- **Reduction step of Robinson's Lemma 4, rows.** If row `k` is never played in `[s, s + L]`,
then the increase of the gap over that interval is controlled by a bound on plays of the matrix
with row `k` deleted whose initial extrema satisfy `max V′ 0 ≤ min U′ 0`. -/
theorem gap_le_of_row_unused (h : IsRobinsonPlayUpTo A U V r c H) {s L : ℕ}
    (hsL : s + L ≤ H) (k : ι) (hk : ∀ τ, s ≤ τ → τ ≤ s + L → r τ ≠ k) {δ : ℝ}
    (hsub : ∀ (U' : ℕ → κ → ℝ) (V' : ℕ → {x // x ≠ k} → ℝ) (r' : ℕ → {x // x ≠ k})
      (c' : ℕ → κ), IsRobinsonPlayUpTo (A.submatrix Subtype.val id) U' V' r' c' L →
        V' 0 (r' 0) ≤ U' 0 (c' 0) → V' L (r' L) - U' L (c' L) ≤ δ * L) :
    V (s + L) (r (s + L)) - U (s + L) (c (s + L)) ≤ V s (r s) - U s (c s) + δ * L := by
  classical
  set g := V s (r s) - U s (c s) with hg
  have hs : r s ≠ k := hk s le_rfl (by omega)
  let r' : ℕ → {x // x ≠ k} := fun t =>
    if hr : r (s + t) = k then ⟨r s, hs⟩ else ⟨r (s + t), hr⟩
  have hr' : ∀ t ≤ L, (r' t : ι) = r (s + t) := by
    intro t ht
    simp [r', hk (s + t) (by omega) (by omega)]
  have hsys : IsRobinsonPlayUpTo (A.submatrix Subtype.val id) (fun t => U (s + t))
      (fun t x => V (s + t) x - g) r' (fun t => c (s + t)) L :=
    { row_best := fun t ht x => by
        show V (s + t) x - g ≤ V (s + t) (r' t : ι) - g
        rw [hr' t ht]
        linarith [h.row_best (s + t) (by omega) x]
      col_best := fun t ht j => h.col_best (s + t) (by omega) j
      U_succ := fun t ht j => by
        simp only [Matrix.submatrix_apply, id]
        rw [hr' t ht.le, ← h.U_succ (s + t) (by omega) j]
        rfl
      V_succ := fun t ht x => by
        simp only [Matrix.submatrix_apply, id]
        rw [show s + (t + 1) = s + t + 1 by omega, h.V_succ (s + t) (by omega) x]
        ring }
  have h0 : V s (r' 0 : ι) - g ≤ U (s + 0) (c (s + 0)) := by
    rw [hr' 0 (Nat.zero_le _)]
    simp [hg]
  have := hsub _ _ _ _ hsys (by simpa using h0)
  rw [hr' L le_rfl] at this
  linarith

/-- **Reduction step of Robinson's Lemma 4, columns**, obtained from the row case applied to the
transposed play. -/
theorem gap_le_of_col_unused (h : IsRobinsonPlayUpTo A U V r c H) {s L : ℕ}
    (hsL : s + L ≤ H) (k : κ) (hk : ∀ τ, s ≤ τ → τ ≤ s + L → c τ ≠ k) {δ : ℝ}
    (hsub : ∀ (U' : ℕ → ι → ℝ) (V' : ℕ → {y // y ≠ k} → ℝ) (r' : ℕ → {y // y ≠ k})
      (c' : ℕ → ι), IsRobinsonPlayUpTo ((-A.transpose).submatrix Subtype.val id) U' V' r' c' L →
        V' 0 (r' 0) ≤ U' 0 (c' 0) → V' L (r' L) - U' L (c' L) ≤ δ * L) :
    V (s + L) (r (s + L)) - U (s + L) (c (s + L)) ≤ V s (r s) - U s (c s) + δ * L := by
  have := h.transpose.gap_le_of_row_unused hsL k hk hsub
  simp only [Pi.neg_apply] at this
  linarith

end IsRobinsonPlayUpTo

end Basic

/-- **Robinson's Lemma 4 (uniform form).** Fix an entry bound `a`, a size `N` and `ε > 0`.
There is a time `T` such that for every matrix with at most `N` rows plus columns and entries
bounded by `a` in absolute value, and every play satisfying `max V 0 ≤ min U 0`, the bracket
gap at every time `t ≥ T` (within the horizon) is at most `ε t`. -/
theorem exists_gap_le_uniform (a : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ (α β : Type u) [Fintype α] [Fintype β], Fintype.card α + Fintype.card β ≤ N →
      ∀ (A : Matrix α β ℝ), (∀ i j, |A i j| ≤ a) →
      ∀ (U : ℕ → β → ℝ) (V : ℕ → α → ℝ) (r : ℕ → α) (c : ℕ → β) (H : ℕ),
        IsRobinsonPlayUpTo A U V r c H → V 0 (r 0) ≤ U 0 (c 0) →
        ∀ t, T ≤ t → t ≤ H → V t (r t) - U t (c t) ≤ ε * t := by
  induction N generalizing ε with
  | zero =>
    refine ⟨0, fun α β _ _ hcard A hA U V r c H h h0 t _ _ => ?_⟩
    have := Fintype.card_pos_iff.2 ⟨r 0⟩
    omega
  | succ N ih =>
    obtain ⟨T₁, hT₁⟩ := ih (half_pos hε)
    refine ⟨⌈12 * a * (max T₁ 1 : ℕ) / ε⌉₊,
      fun α β _ _ hcard A hA U V r c H h h0 t ht htH => ?_⟩
    classical
    set L : ℕ := max T₁ 1 with hLdef
    have ha : 0 ≤ a := (abs_nonneg _).trans (hA (r 0) (c 0))
    have hL1 : 1 ≤ L := le_max_right _ _
    have hLT : T₁ ≤ L := le_max_left _ _
    have hLpos : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    -- One block of length `L`: either everything is played, or the induction hypothesis applies.
    have block : ∀ s, s + L ≤ H →
        V (s + L) (r (s + L)) - U (s + L) (c (s + L)) ≤ 4 * a * L ∨
        V (s + L) (r (s + L)) - U (s + L) (c (s + L)) ≤
          V s (r s) - U s (c s) + ε / 2 * L := by
      intro s hsL
      by_cases hrow : ∀ i, ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ r τ = i
      · by_cases hcol : ∀ j, ∃ τ, s ≤ τ ∧ τ ≤ s + L ∧ c τ = j
        · exact Or.inl (h.gap_le_of_all_used hA h0 hsL hrow hcol)
        · push Not at hcol
          obtain ⟨k, hk⟩ := hcol
          refine Or.inr (h.gap_le_of_col_unused hsL k hk ?_)
          intro U' V' r' c' hsys h0'
          have hlt : Fintype.card {y // y ≠ k} < Fintype.card β :=
            Fintype.card_subtype_lt (p := fun y => y ≠ k) (x := k) (by simp)
          exact hT₁ {y // y ≠ k} α (by omega) _ (fun y i => by simpa using hA i y.1)
            U' V' r' c' L hsys h0' L hLT le_rfl
      · push Not at hrow
        obtain ⟨k, hk⟩ := hrow
        refine Or.inr (h.gap_le_of_row_unused hsL k hk ?_)
        intro U' V' r' c' hsys h0'
        have hlt : Fintype.card {x // x ≠ k} < Fintype.card α :=
          Fintype.card_subtype_lt (p := fun x => x ≠ k) (x := k) (by simp)
        exact hT₁ {x // x ≠ k} β (by omega) _ (fun x j => by simpa using hA x.1 j)
          U' V' r' c' L hsys h0' L hLT le_rfl
    -- Iterate the blocks.
    have blocks : ∀ q : ℕ, q * L ≤ H →
        V (q * L) (r (q * L)) - U (q * L) (c (q * L)) ≤ 4 * a * L + q * (ε / 2 * L) := by
      intro q
      induction q with
      | zero =>
        intro _
        simp only [zero_mul, Nat.cast_zero]
        nlinarith
      | succ q ihq =>
        intro hq
        have he : (q + 1) * L = q * L + L := by ring
        rw [he] at hq ⊢
        have hprev := ihq (by omega)
        have hεL : 0 ≤ ε / 2 * L := mul_nonneg (half_pos hε).le hLpos
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        push_cast
        rcases block (q * L) hq with hb | hb
        · nlinarith
        · nlinarith
    -- Finish with the incomplete last block.
    have hdm := Nat.div_add_mod' t L
    have hmod : t % L < L := Nat.mod_lt _ (by omega)
    have hstep := h.gap_add_le hA (t / L * L) (t % L) (by omega)
    rw [hdm] at hstep
    have hblk := blocks (t / L) (by nlinarith [Nat.div_mul_le_self t L])
    have hqL : ((t / L : ℕ) : ℝ) * L ≤ t := by
      exact_mod_cast Nat.div_mul_le_self t L
    have hrem : ((t % L : ℕ) : ℝ) ≤ L := by exact_mod_cast hmod.le
    have hT : 12 * a * L / ε ≤ t := (Nat.ceil_le).1 ht
    rw [div_le_iff₀ hε] at hT
    have h₁ := mul_le_mul_of_nonneg_left hqL (half_pos hε).le
    have h₂ := mul_le_mul_of_nonneg_left hrem (mul_nonneg two_pos.le ha)
    nlinarith

/-- **Robinson's Lemma 4 for an infinite play.** If `max V 0 ≤ min U 0`, then for every
`ε > 0` the bracket gap is eventually at most `ε t`. -/
theorem IsRobinsonPlay.eventually_gap_le {ι κ : Type u} [Finite ι] [Finite κ]
    {A : Matrix ι κ ℝ} {U : ℕ → κ → ℝ} {V : ℕ → ι → ℝ} {r : ℕ → ι} {c : ℕ → κ}
    (h : IsRobinsonPlay A U V r c) (h0 : V 0 (r 0) ≤ U 0 (c 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, V t (r t) - U t (c t) ≤ ε * t := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨T, hT⟩ := exists_gap_le_uniform (∑ i, ∑ j, |A i j|)
    (Fintype.card ι + Fintype.card κ) hε
  have hA : ∀ i j, |A i j| ≤ ∑ i, ∑ j, |A i j| := fun i j =>
    (single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |A i j|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  filter_upwards [Filter.eventually_ge_atTop T] with t ht
  exact hT ι κ le_rfl A hA U V r c t (h.upTo t) h0 t ht le_rfl

end MathlibExt.GameTheory.FictitiousPlay

end
