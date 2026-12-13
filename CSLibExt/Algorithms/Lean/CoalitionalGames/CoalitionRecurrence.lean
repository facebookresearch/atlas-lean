/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.CoalitionCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Include–exclude recurrence for coalition counts

The dynamic program for coalition counts by weight and size processes the players one at a time.
`includeExcludeStep` adds one player of weight `a`: a coalition either excludes the player or
includes it, and in the second case deleting the player leaves a coalition of weight `x - a` and
size `c - 1`. `includeExcludeTable a k` is the table after `k` steps, starting from the table that
counts the empty coalition once, and `includeExcludeTableTrunc a B k` is the same iteration
computed only on the weights `x ≤ B`.

`coalitionCount_include_exclude_recurrence` proves that, for any listing of the players other than
`i`, the table after `k` steps counts the coalitions of the first `k` listed players by weight and
size, so the final table is `coalitionCount w i`, and that the truncated iteration agrees with it
on `x ≤ B`.

## References

* Staudacher et al., *Computing power indices for weighted voting games via dynamic programming*,
  Operations Research and Decisions 31(2) (2021), §3, Theorem 2 and Example 3,
  https://real.mtak.hu/138847/1/157620-20published.pdf.
* T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of weighted
  majority games*, Journal of the Operations Research Society of Japan 43(1) (2000), §2 and §5.2,
  https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf.
-/

open scoped BigOperators

namespace CoalitionCounts

/-- One include–exclude dynamic-programming step with new-player weight `a`:
coalitions excluding the new player keep their count `F x c`, while coalitions
including that player are counted by deleting the player (weight `a`, one member). -/
@[expose] public def includeExcludeStep (a : ℕ) (F : ℕ → ℕ → ℕ) (x c : ℕ) : ℕ :=
  if a ≤ x ∧ 1 ≤ c then F x c + F (x - a) (c - 1) else F x c

/-- The dynamic-programming table after processing $k$ players of weights
$a(0), \ldots, a(k - 1)$. The boundary table counts the empty coalition once. -/
@[expose] public def includeExcludeTable (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x c => if x = 0 ∧ c = 0 then 1 else 0)
    (fun k table => includeExcludeStep (a k) table) k

/-- The truncated table: at every step only the entries with $x \le B$ are computed
(entries with $B < x$ are left at $0$). -/
@[expose] public def includeExcludeTableTrunc (a : ℕ → ℕ) (B : ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun x c => if x = 0 ∧ c = 0 then 1 else 0)
    (fun k table x c => if x ≤ B then includeExcludeStep (a k) table x c else 0) k

/-- The first `k` players of the listing `j`. -/
@[expose] public def listedPlayers {n : ℕ} (j : ℕ → Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.image j (Finset.range k)

/-- `j` lists the players other than `i` exactly once: its first `n - 1` values
avoid `i`, cover every other player, and are pairwise distinct. -/
@[expose] public def IsPlayerListing {n : ℕ} (i : Fin n) (j : ℕ → Fin n) : Prop :=
  (∀ t : ℕ, t < n - 1 → j t ≠ i) ∧
    (∀ s ∈ Finset.univ.erase i, ∃ t : ℕ, t < n - 1 ∧ j t = s) ∧
    ∀ t₁ t₂ : ℕ, t₁ < n - 1 → t₂ < n - 1 → j t₁ = j t₂ → t₁ = t₂

private theorem includeExcludeTable_zero (a : ℕ → ℕ) :
    includeExcludeTable a 0 = fun x c => if x = 0 ∧ c = 0 then 1 else 0 :=
  rfl

private theorem includeExcludeTable_succ (a : ℕ → ℕ) (k : ℕ) :
    includeExcludeTable a (k + 1) = includeExcludeStep (a k) (includeExcludeTable a k) :=
  rfl

/-- Adding a player `p ∉ s`: the subsets of `insert p s` of size `c` and weight `x` are those of
`s`, together with `insert p S` for the subsets `S` of `s` of size `c - 1` and weight `x - w p`
when `w p ≤ x` and `1 ≤ c`. -/
private theorem card_filter_powerset_insert {n : ℕ} (w : Fin n → ℕ) {p : Fin n}
    {s : Finset (Fin n)} (hp : p ∉ s) (x c : ℕ) :
    (((insert p s).powerset).filter (fun S => S.card = c ∧ ∑ q ∈ S, w q = x)).card =
      if w p ≤ x ∧ 1 ≤ c then
        (s.powerset.filter (fun S => S.card = c ∧ ∑ q ∈ S, w q = x)).card +
          (s.powerset.filter (fun S => S.card = c - 1 ∧ ∑ q ∈ S, w q = x - w p)).card
      else (s.powerset.filter (fun S => S.card = c ∧ ∑ q ∈ S, w q = x)).card := by
  have hnot : ∀ S ∈ s.powerset, p ∉ S := fun S hS h => hp (Finset.mem_powerset.1 hS h)
  rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.filter_image, Finset.card_image_of_injOn]
    · split_ifs with h
      · congr 1
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro S hS
        simp only [Finset.card_insert_of_notMem (hnot S hS), Finset.sum_insert (hnot S hS)]
        omega
      · rw [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        simp only [Finset.card_insert_of_notMem (hnot S hS), Finset.sum_insert (hnot S hS)]
        omega
    · intro A hA B hB hAB
      have hA' := hnot A (Finset.mem_filter.1 hA).1
      have hB' := hnot B (Finset.mem_filter.1 hB).1
      calc A = (insert p A).erase p := (Finset.erase_insert hA').symm
        _ = (insert p B).erase p := by rw [hAB]
        _ = B := Finset.erase_insert hB'
  · rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h2).1
    exact hnot _ (Finset.mem_filter.1 h1).1 (Finset.mem_insert_self p T)

private theorem listedPlayers_succ {n : ℕ} (j : ℕ → Fin n) (k : ℕ) :
    listedPlayers j (k + 1) = insert (j k) (listedPlayers j k) := by
  simp [listedPlayers, Finset.range_add_one, Finset.image_insert]

/-- The table after `k ≤ m` steps counts coalitions of the first `k` listed players, when the
first `m` values of the listing are pairwise distinct. -/
private theorem includeExcludeTable_eq_card {n : ℕ} (w : Fin n → ℕ) (j : ℕ → Fin n) (m : ℕ)
    (hinj : ∀ t₁ t₂ : ℕ, t₁ < m → t₂ < m → j t₁ = j t₂ → t₁ = t₂) :
    ∀ k : ℕ, k ≤ m → ∀ x c : ℕ,
      includeExcludeTable (fun t => w (j t)) k x c =
        (((listedPlayers j k).powerset).filter
          (fun S => S.card = c ∧ ∑ s ∈ S, w s = x)).card := by
  intro k
  induction k with
  | zero =>
    intro _ x c
    rw [includeExcludeTable_zero]
    by_cases h : x = 0 ∧ c = 0
    · simp [h, listedPlayers, Finset.filter_singleton]
    · simp [h, listedPlayers, Finset.filter_singleton, eq_comm (a := 0)]
      omega
  | succ k ih =>
    intro hk x c
    have hjk : j k ∉ listedPlayers j k := by
      simp only [listedPlayers, Finset.mem_image, Finset.mem_range]
      rintro ⟨t, ht, htk⟩
      exact absurd (hinj t k (by omega) (by omega) htk) (by omega)
    rw [listedPlayers_succ, card_filter_powerset_insert w hjk, includeExcludeTable_succ]
    simp only [includeExcludeStep, ih (by omega)]

/-- With all weights `1`, a coalition's weight is its size. -/
private theorem coalitionCount_one {n : ℕ} (i : Fin n) (x c : ℕ) :
    coalitionCount (fun _ => 1) i x c = if x = c then (n - 1).choose c else 0 := by
  unfold coalitionCount coalitionBin
  simp only [← Finset.card_eq_sum_ones]
  split_ifs with h
  · subst h
    have hset : (Finset.univ.erase i).powerset.filter (fun S => S.card = x ∧ S.card = x) =
        Finset.powersetCard x (Finset.univ.erase i) := by
      rw [Finset.powersetCard_eq_filter]
      exact Finset.filter_congr fun S _ => and_self_iff
    rw [hset, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro S - ⟨h1, h2⟩
    omega

/-- Entries beyond the total weight of the first `k` players, or beyond size `k`, vanish. -/
private theorem includeExcludeTable_eq_zero (a : ℕ → ℕ) : ∀ k x c : ℕ,
    (∑ t ∈ Finset.range k, a t < x ∨ k < c) → includeExcludeTable a k x c = 0 := by
  intro k
  induction k with
  | zero =>
    intro x c h
    simp only [Finset.range_zero, Finset.sum_empty] at h
    change (if x = 0 ∧ c = 0 then 1 else 0) = 0
    rw [ite_eq_right (by omega)]
  | succ k ih =>
    intro x c h
    rw [Finset.sum_range_succ] at h
    rw [includeExcludeTable_succ]
    simp only [includeExcludeStep]
    split_ifs with h'
    · rw [ih x c (by omega), ih (x - a k) (c - 1) (by omega)]
    · exact ih x c (by omega)

/-- Include–exclude recurrence for coalition counts by size and weight. The tables
`includeExcludeTable a` are defined by the boundary condition (the `(0, 0)` entry
is `1`, all others `0`) and the include–exclude step. For every listing `j` of the
players other than `i`, put `a t = w (j t)`. For `0 ≤ k ≤ n - 1`, the table after
`k` steps counts coalitions of the first `k` listed players by weight and size; at
`k = n - 1` it is `coalitionCount w i`. Truncation: entries with `x ≤ B` after one
step are determined by entries with `x ≤ B` before it, hence the truncated iteration
agrees with the full tables on `x ≤ B` and recovers `coalitionCount w i` there. The
final conjuncts give the examples: weights `(4, 2, 1)` processed in this order yield
one coalition each at `(0, 0)`, `(1, 1)`, `(2, 1)`, `(3, 2)`, `(4, 1)`, `(5, 2)`,
`(6, 2)`, `(7, 3)`; for weights `(1, 1, 1)` every excluded player gives
`H(0, 0) = 1`, `H(1, 1) = 2`, `H(2, 2) = 1`. Weights may be zero: the excluding
and including cases are disjoint even then.

Source: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 and Example 3 (p. 129),
https://real.mtak.hu/138847/1/157620-20published.pdf — the positive-weight prefix
recurrence and the `(4, 2, 1)` example.

Source: T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf — nonnegative
weights and the update by equal-weight classes below the quota. These passages do not
state the one-step agreement for arbitrary input tables and cutoffs, or the separate
`(1, 1, 1)` example. -/
public theorem coalitionCount_include_exclude_recurrence :
    (∀ (a : ℕ → ℕ) (x c : ℕ),
      includeExcludeTable a 0 x c = (if x = 0 ∧ c = 0 then 1 else 0) ∧
      ∀ k : ℕ,
        includeExcludeTable a (k + 1) x c =
          (if a k ≤ x ∧ 1 ≤ c
           then includeExcludeTable a k x c +
             includeExcludeTable a k (x - a k) (c - 1)
           else includeExcludeTable a k x c)) ∧
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (j : ℕ → Fin n),
      IsPlayerListing i j →
        (∀ k : ℕ, k ≤ n - 1 →
          ∀ x c : ℕ,
            includeExcludeTable (fun t => w (j t)) k x c =
              (((listedPlayers j k).powerset).filter
                (fun S => S.card = c ∧ ∑ s ∈ S, w s = x)).card) ∧
        ∀ x c : ℕ,
          includeExcludeTable (fun t => w (j t)) (n - 1) x c =
            coalitionCount w i x c) ∧
    (∀ (B a₀ : ℕ) (F G : ℕ → ℕ → ℕ),
      (∀ x c : ℕ, x ≤ B → F x c = G x c) →
        ∀ x c : ℕ, x ≤ B → includeExcludeStep a₀ F x c = includeExcludeStep a₀ G x c) ∧
    (∀ (a : ℕ → ℕ) (B k x c : ℕ),
      x ≤ B → includeExcludeTableTrunc a B k x c = includeExcludeTable a k x c) ∧
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (j : ℕ → Fin n) (B : ℕ),
      IsPlayerListing i j →
        ∀ x c : ℕ,
          x ≤ B →
            includeExcludeTableTrunc (fun t => w (j t)) B (n - 1) x c =
              coalitionCount w i x c) ∧
    (let a : ℕ → ℕ := fun t => if t = 0 then 4 else if t = 1 then 2 else 1
     ∀ x c : ℕ,
       includeExcludeTable a 3 x c =
         (if (x = 0 ∧ c = 0) ∨ (x = 1 ∧ c = 1) ∨ (x = 2 ∧ c = 1) ∨
             (x = 3 ∧ c = 2) ∨ (x = 4 ∧ c = 1) ∨ (x = 5 ∧ c = 2) ∨
             (x = 6 ∧ c = 2) ∨ (x = 7 ∧ c = 3) then 1 else 0)) ∧
    (let w : Fin 3 → ℕ := fun _ => 1
     ∀ (i : Fin 3) (x c : ℕ),
       coalitionCount w i x c =
         (if x = 0 ∧ c = 0 then 1 else if x = 1 ∧ c = 1 then 2
          else if x = 2 ∧ c = 2 then 1 else 0)) := by
  have hstep : ∀ (B a₀ : ℕ) (F G : ℕ → ℕ → ℕ),
      (∀ x c : ℕ, x ≤ B → F x c = G x c) →
        ∀ x c : ℕ, x ≤ B → includeExcludeStep a₀ F x c = includeExcludeStep a₀ G x c := by
    intro B a₀ F G hFG x c hx
    simp only [includeExcludeStep]
    rw [hFG x c hx, hFG (x - a₀) (c - 1) (by omega)]
  have htrunc : ∀ (a : ℕ → ℕ) (B k x c : ℕ),
      x ≤ B → includeExcludeTableTrunc a B k x c = includeExcludeTable a k x c := by
    intro a B k
    induction k with
    | zero => intro x c _; rfl
    | succ k ih =>
      intro x c hx
      change (if x ≤ B then includeExcludeStep (a k) (includeExcludeTableTrunc a B k) x c
        else 0) = includeExcludeStep (a k) (includeExcludeTable a k) x c
      rw [ite_eq_left hx]
      exact hstep B (a k) _ _ ih x c hx
  have hlisting : ∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (j : ℕ → Fin n),
      IsPlayerListing i j →
        (∀ k : ℕ, k ≤ n - 1 →
          ∀ x c : ℕ,
            includeExcludeTable (fun t => w (j t)) k x c =
              (((listedPlayers j k).powerset).filter
                (fun S => S.card = c ∧ ∑ s ∈ S, w s = x)).card) ∧
        ∀ x c : ℕ,
          includeExcludeTable (fun t => w (j t)) (n - 1) x c =
            coalitionCount w i x c := by
    intro n w i j hj
    have hlist : listedPlayers j (n - 1) = Finset.univ.erase i := by
      ext s
      simp only [listedPlayers, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact Finset.mem_erase.2 ⟨hj.1 t ht, Finset.mem_univ _⟩
      · exact hj.2.1 s
    have hcount := includeExcludeTable_eq_card w j (n - 1) hj.2.2
    refine ⟨hcount, fun x c => ?_⟩
    rw [hcount (n - 1) le_rfl, hlist]
    rfl
  refine ⟨fun a x c => ⟨rfl, fun k => rfl⟩, hlisting, hstep, htrunc, ?_, ?_, ?_⟩
  · intro n w i j B hj x c hx
    rw [htrunc _ B (n - 1) x c hx]
    exact (hlisting n w i j hj).2 x c
  · intro a x c
    change includeExcludeTable (fun t => if t = 0 then 4 else if t = 1 then 2 else 1) 3 x c = _
    by_cases hb : x ≤ 7 ∧ c ≤ 3
    · obtain ⟨hx, hc⟩ := hb
      interval_cases x <;> interval_cases c <;> decide
    · rw [includeExcludeTable_eq_zero _ 3 x c (by simp [Finset.sum_range_succ]; omega),
        ite_eq_right (by omega)]
  · intro w i x c
    change coalitionCount (fun _ => 1) i x c = _
    rw [coalitionCount_one]
    by_cases h : x = c
    · subst h
      rw [ite_eq_left rfl]
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x) with h | h | h | h
      · subst h; decide
      · subst h; decide
      · subst h; decide
      · rw [Nat.choose_eq_zero_of_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end CoalitionCounts
