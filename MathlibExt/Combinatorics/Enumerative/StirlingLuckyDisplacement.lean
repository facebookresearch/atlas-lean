/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Count
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Combinatorics.Enumerative.LuckyCars
public import MathlibExt.Combinatorics.Enumerative.StirlingPermutation

/-!
# Lucky and displacement statistics of Stirling permutations

A Stirling permutation of order `n` is MathlibExt's
`MetaMathlibExt.IsStirlingPermutation n w` for a word `w : Fin (2 * n) → ℕ`
(`w(1) ⋯ w(2n)` is `w 0, …, w (2n-1)`). It is read as a parking function of
length `2n`: car `i + 1` prefers spot `w i`. Parking is the existing greedy
outcome `MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted.parkSpots`
(zero-based), applied to the zero-based preferences `stirlingPref w`. Car and
spot numbers in the statements below are the paper's one-based numbers: the car
at index `i : Fin (2 * n)` is car `i + 1`, and `stirlingParkSpot w i` is its
one-based spot `p(i + 1)`.

For `n ≥ 1`, an admissible lucky set `S` of order `n` yields two admissible lucky sets of
order `n + 1`: `S` itself and `insert (2 * n + 1) S`.

For a Stirling permutation of order `n ≥ 1`, only car 1 is lucky exactly when, for each
`2 ≤ x ≤ n`, all of the first `x` preferences are less than `x`.

## References

* Laura Colmenarejo, Jennifer Elder, Kimberly J. Harry, Dorian Smith, Aleyah Dawkins,
  Pamela E. Harris, Selvi Kara, and Bridget Eileen Tenner,
  *On the Lucky and Displacement Statistics of Stirling Permutations*,
  Journal of Integer Sequences 27 (2024), Article 24.6.7, pp. 1–24. The extension of
  admissible lucky sets follows Theorem 23 (p. 11), and the penultimate-car characterization
  follows Theorem 31 (p. 13). The characterization of extremely unlucky permutations follows
  Corollary 11 (p. 7), using the greedy parking rule underlying Lemma 9 (p. 6).
* The argument for stability of parking spots on the prefix adapts the comparison by skipped
  spots in `ExtremelyLuckyDisplacement.spot_eq_at_high` in this module
  (`MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement`).
-/

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted (parkSpots)

namespace MetaMathlibExt

@[expose] public section

/-- **Zero-based preferences of a word.** Let $w = w_1 \cdots w_{2n}$ be a word of natural
numbers, read as the preferences of $2n$ cars for spots numbered $0, \dots, 2n - 1$. Car
$i \in \{1, \dots, 2n\}$ prefers the spot $(w_i - 1) \bmod 2n$, where $w_i - 1$ is truncated at
$0$. When every $w_i$ lies in $\{1, \dots, 2n\}$, for example when $w$ is a Stirling permutation
of order $n$, this is the spot $w_i - 1$, which is spot $w_i$ in the one-based numbering.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Section 1 (Stirling permutations read as parking functions of length `2n`). -/
public def stirlingPref {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(w i - 1) % (2 * n), Nat.mod_lt _ i.pos⟩

/-- **Parking spot of a car.** Let $w = w_1 \cdots w_{2n}$ be a word of natural numbers. Car $i$
prefers spot $q_i = ((w_i - 1) \bmod 2n) + 1$, where $w_i - 1$ is truncated at $0$; when every
$w_i$ lies in $\{1, \dots, 2n\}$, this is $q_i = w_i$. Cars $1, \dots, 2n$ arrive in order, and
car $i$ parks in the least spot $p(i) \in \{q_i, \dots, 2n\}$ not taken by an earlier car, or in
$p(i) = q_i$ if there is no such spot. The parking spot of car $i \in \{1, \dots, 2n\}$ is $p(i)$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 5.1. -/
public def stirlingParkSpot {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : ℕ :=
  (parkSpots (stirlingPref w) i).val + 1

/-- **The lucky set of a word.** Let $w = w_1 \cdots w_{2n}$ be a word of natural numbers. Car
$i$ prefers spot $q_i = ((w_i - 1) \bmod 2n) + 1$, where $w_i - 1$ is truncated at $0$; when
every $w_i$ lies in $\{1, \dots, 2n\}$, this is $q_i = w_i$. Cars $1, \dots, 2n$ arrive in
order, and car $i$ parks in the least spot $p(i) \in \{q_i, \dots, 2n\}$ not taken by an
earlier car, or in $p(i) = q_i$ if there is no such spot. The lucky set $\mathrm{Lucky}(w)$
is the set of cars $i \in \{1, \dots, 2n\}$ with $p(i) = w_i$; when every $w_i$ lies in
$\{1, \dots, 2n\}$, these are the cars that park in their preferred spot.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 1.2. -/
public def stirlingLuckySet {n : ℕ} (w : Fin (2 * n) → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i => stirlingParkSpot w i = w i).image fun i => i.val + 1

/-- **Lucky car membership.** For a word of length $2n$ and an index $i : \mathrm{Fin}(2n)$,
car $i+1$ is in the lucky set if and only if it parks in the spot numbered by its letter. -/
public theorem mem_stirlingLuckySet_iff {n : ℕ} {w : Fin (2 * n) → ℕ} {i : Fin (2 * n)} :
    i.val + 1 ∈ stirlingLuckySet w ↔ stirlingParkSpot w i = w i := by
  rw [stirlingLuckySet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, heq⟩
    obtain rfl : j = i := Fin.ext (Nat.add_right_cancel heq)
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- **Displacement of a car.** Let $w = w_1 \cdots w_{2n}$ be a word of natural numbers. Car
$i$ prefers spot $q_i = ((w_i - 1) \bmod 2n) + 1$, where $w_i - 1$ is truncated at $0$; when
every $w_i$ lies in $\{1, \dots, 2n\}$, this is $q_i = w_i$. Cars $1, \dots, 2n$ arrive in
order, and car $i$ parks in the least spot $p(i) \in \{q_i, \dots, 2n\}$ not taken by an
earlier car, or in $p(i) = q_i$ if there is no such spot. The displacement of car $i$ is
$d(i) = p(i) - w_i$, where the subtraction is truncated at $0$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 5.1; the tuple `i ↦ d(i + 1)` is the displacement composition
`dis(w)` (Definition 5.4). -/
public def stirlingDisplacement {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : ℕ :=
  stirlingParkSpot w i - w i

/-- **Total displacement of a word.** Let $w = w_1 \cdots w_{2n}$ be a word of natural numbers,
and for $i \in \{1, \dots, 2n\}$ let $d(i)$ be the displacement of car $i$ in $w$. The total
displacement of $w$ is $d(w) = \sum_{i=1}^{2n} d(i)$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 5.1. -/
public def stirlingTotalDisplacement {n : ℕ} (w : Fin (2 * n) → ℕ) : ℕ :=
  ∑ i, stirlingDisplacement w i

/-- **Admissible lucky sets.** Let $n$ be a natural number. A finite set $S$ of natural numbers
is an $n$-admissible lucky set if $S = \mathrm{Lucky}(w)$ for some Stirling permutation $w$ of
order $n$, where $\mathrm{Lucky}(w)$ is the set of lucky cars of $w$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 3.1. -/
public def IsAdmissibleLuckySet (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ w : Fin (2 * n) → ℕ, IsStirlingPermutation n w ∧ stirlingLuckySet w = S

/-- **Lucky sets of 1122 and 1221.** Read as parking functions of length $4$, the Stirling
permutation $1122$ has car $1$ as its only lucky car, and $1221$ has exactly cars $1$ and $2$
lucky: $\mathrm{Lucky}(1122) = \{1\}$ and $\mathrm{Lucky}(1221) = \{1, 2\}$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definitions 1.2 and 3.1. -/
public theorem stirlingLuckySet_small :
    stirlingLuckySet (n := 2) ![1, 1, 2, 2] = {1} ∧
      stirlingLuckySet (n := 2) ![1, 2, 2, 1] = {1, 2} := by
  decide

/-- **Displacement compositions of 1122 and 11244233.** The displacement composition of a word
$w = w_1 \cdots w_{2n}$ is $\mathrm{dis}(w) = (d(1), \dots, d(2n))$, where $d(i)$ is the
displacement of car $i$. For the Stirling permutations $1122$ of order $2$ and $11244233$ of
order $4$, $\mathrm{dis}(1122) = (0, 1, 1, 2)$ and
$\mathrm{dis}(11244233) = (0, 1, 1, 0, 1, 4, 4, 5)$ (the paper's Example 5.5).

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Definition 5.4 and Example 5.5. -/
public theorem stirlingDisplacement_small :
    (fun i => stirlingDisplacement (n := 2) ![1, 1, 2, 2] i) = ![0, 1, 1, 2] ∧
      (fun i => stirlingDisplacement (n := 4) ![1, 1, 2, 4, 4, 2, 3, 3] i) =
        ![0, 1, 1, 0, 1, 4, 4, 5] := by
  decide

namespace IsAdmissibleLuckySet

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

private theorem parkSpots_first {m : ℕ} (f : Fin m → Fin m) (i : Fin m) (hi : i.val = 0) :
    parkSpots f i = f i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    obtain rfl : i = 0 := Fin.ext hi
    simp [parkSpots, List.ofFn_succ, parkSpotsFrom, nextFreeSpot_of_notMem]

/-- If each spot up to the last preference is occupied or requested in the prefix, and at
least one spot will still be free, the last car parks away from its preference. -/
private theorem parkSpotsFrom_last_ne {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m))
    (a d : Fin m) (hcard : occ.card + l.length < m)
    (hcover : ∀ q ≤ a, q ∈ occ ∨ q ∈ l) :
    (parkSpotsFrom (l ++ [a]) occ).getD l.length d ≠ a := by
  induction l generalizing occ with
  | nil =>
    have hfull (q : Fin m) (hq : q ≤ a) : q ∈ occ := by simpa using hcover q hq
    have hne : occ ≠ Finset.univ := by
      intro heq
      simp [heq] at hcard
    obtain ⟨q, hq⟩ : ∃ q, q ∉ occ := by simpa [Finset.eq_univ_iff_forall] using hne
    have hfree : (Finset.univ.filter (fun q : Fin m => a ≤ q ∧ q ∉ occ)).Nonempty :=
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge (fun h => hq (hfull q h)), hq⟩⟩
    simp only [List.nil_append, parkSpotsFrom, List.length_nil, List.getD_cons_zero, nextFreeSpot,
      dite_eq_left hfree]
    intro heq
    have hnot := (Finset.mem_filter.mp (Finset.min'_mem _ hfree)).2.2
    rw [heq] at hnot
    exact hnot (hfull a le_rfl)
  | cons b l ih =>
    have hb : b ∈ insert (nextFreeSpot occ b) occ := by
      by_cases h : b ∈ occ
      · exact Finset.mem_insert_of_mem h
      · simp [nextFreeSpot_of_notMem h]
    apply ih
    · have := Finset.card_insert_le (nextFreeSpot occ b) occ
      simp only [List.length_cons] at hcard
      omega
    · intro q hq
      rcases hcover q hq with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl hb
        · exact Or.inr h

private theorem parkSpots_last_ne {m : ℕ} (f : Fin m → Fin m) (i : Fin m)
    (hi : i.val + 1 = m) (hcover : ∀ q ≤ f i, ∃ j < i, f j = q) : parkSpots f i ≠ f i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    obtain rfl : i = Fin.last m := Fin.ext (by simpa using hi)
    rw [parkSpots, List.ofFn_succ', List.concat_eq_append]
    let l := List.ofFn (fun j : Fin m => f j.castSucc)
    have hmem (q : Fin (m + 1)) (hq : q ≤ f (Fin.last m)) : q ∈ l := by
      obtain ⟨j, hj, rfl⟩ := hcover q hq
      exact List.mem_ofFn.mpr ⟨⟨j.val, hj⟩, rfl⟩
    simpa only [l, List.length_ofFn, Fin.val_last] using
      parkSpotsFrom_last_ne l ∅ (f (Fin.last m)) (Fin.last m) (by simp [l])
        (fun q hq => Or.inr (hmem q hq))

private theorem pref_val_add_one_of_mem {n : ℕ} {w : Fin (2 * n) → ℕ}
    (i : Fin (2 * n)) (hi : w i ∈ Finset.Icc 1 n) : (stirlingPref w i).val + 1 = w i := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  simp only [stirlingPref, Nat.mod_eq_of_lt (show w i - 1 < 2 * n by omega)]
  omega

private theorem pref_val_add_one {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n)) : (stirlingPref w i).val + 1 = w i :=
  pref_val_add_one_of_mem i (hw.1 i)

/-- **Necessary conditions for admissible lucky sets.** Let $n \ge 1$. If $S$ is an
$n$-admissible lucky set, then $1 \in S$ and $2n \notin S$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 3.4 (`jis-2024-24.6.7-cor-24`). -/
public theorem one_mem_and_two_mul_not_mem (n : ℕ) (hn : 1 ≤ n)
    (S : Finset ℕ) (hS : IsAdmissibleLuckySet n S) : 1 ∈ S ∧ 2 * n ∉ S := by
  obtain ⟨w, hw, rfl⟩ := hS
  constructor
  · let i : Fin (2 * n) := ⟨0, by omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [stirlingParkSpot, parkSpots_first _ i rfl, pref_val_add_one hw]
  · intro h
    obtain ⟨i, hi, hlast⟩ := Finset.mem_image.mp h
    have hlucky := (Finset.mem_filter.mp hi).2
    have hpref := pref_val_add_one hw i
    rw [stirlingParkSpot, ← hpref] at hlucky
    apply parkSpots_last_ne (stirlingPref w) i hlast _ (Fin.ext (Nat.succ.inj hlucky))
    intro q hq
    -- Each letter occurs twice, so deleting the last car leaves every preference represented.
    have hbound := (Finset.mem_Icc.mp (hw.1 i)).2
    have hletter : q.val + 1 ∈ Finset.Icc 1 n := by
      change q.val ≤ (stirlingPref w i).val at hq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne (by rw [hw.2.1 _ hletter]; decide) i
    have hbefore : j < i := lt_of_le_of_ne (Fin.le_def.mpr (by have := j.isLt; omega)) hne
    refine ⟨j, hbefore, Fin.ext (Nat.succ.inj ?_)⟩
    exact (pref_val_add_one hw j).trans (Finset.mem_filter.mp hj).2

end IsAdmissibleLuckySet

/-- **Left-to-right minima of a Stirling permutation sit at odd positions.** Let
$w = w_1 \cdots w_{2n}$ be a Stirling permutation of order $n$ and let $j \in \{1, \dots, 2n\}$.
If $w_j < w_i$ for every $i < j$, then $j$ is odd.

In the paper, $j$ is the first car preferring spot $w_j$; the hypothesis $w_j < w_i$ for all
$i < j$ already implies this, and $w_j \in \{1, \dots, n\}$ holds for every Stirling permutation.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 3.7 (`jis-2024-24.6.7-lem-27`). -/
public theorem stirling_odd_of_lt_all_before (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (j : Fin (2 * n)) (hj : ∀ i < j, w j < w i) :
    Odd (j.val + 1) := by
  -- Every letter in the prefix has both of its occurrences there.
  have pairs (v : ℕ) (hv : v ∈ (Finset.Iio j).image w) :
      ((Finset.Iio j).filter fun k => w k = v).card = 2 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hij := Finset.mem_Iio.mp hi
    have hfilter : (Finset.Iio j).filter (fun k => w k = w i) =
        Finset.univ.filter (fun k => w k = w i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      intro hk
      rcases lt_trichotomy k j with h | rfl | h
      · exact h
      · exact ((hj i hij).ne hk).elim
      · exact ((hj i hij).asymm (hw.2.2 _ (hw.1 i) i j k hij h rfl hk)).elim
    rw [hfilter]
    exact hw.2.1 _ (hw.1 i)
  have hcard := (Finset.card_eq_sum_card_image w (Finset.Iio j)).trans (Finset.sum_const_nat pairs)
  rw [Fin.card_Iio, Nat.mul_comm _ 2] at hcard
  exact ⟨_, congrArg (· + 1) hcard⟩

namespace stirlingTotalDisplacement_eq

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

/-- Each greedy outcome is at least the corresponding preference. -/
private theorem prefs_le_spots {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m)) :
    List.Forall₂ (· ≤ ·) l (parkSpotsFrom l occ) := by
  induction l generalizing occ with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (le_nextFreeSpot occ a) (ih _)

/-- A missing spot was never requested. If every car could have used it, each car
occupies a fresh spot, so fewer than a full lot of spots have been taken. -/
private theorem missing_spot {m : ℕ} (q : Fin m) (l : List (Fin m)) (occ : Finset (Fin m))
    (hq : q ∉ occ) (hmiss : q ∉ parkSpotsFrom l occ) :
    q ∉ l ∧ ((∀ a ∈ l, a ≤ q) → occ.card + l.length < m) := by
  induction l generalizing occ with
  | nil => simpa using Finset.card_lt_univ_of_notMem hq
  | cons a l ih =>
    simp only [parkSpotsFrom, List.mem_cons, not_or] at hmiss
    obtain ⟨hhead, htail⟩ := hmiss
    obtain ⟨hn, hcard⟩ := ih (insert (nextFreeSpot occ a) occ) (by simp [hhead, hq]) htail
    constructor
    · simp only [List.mem_cons, not_or]
      refine ⟨?_, hn⟩
      rintro rfl
      exact hhead (nextFreeSpot_of_notMem hq).symm
    · intro hle
      have ha : a ≤ q := hle a List.mem_cons_self
      have hfree : (Finset.univ.filter (fun s : Fin m => a ≤ s ∧ s ∉ occ)).Nonempty :=
        ⟨q, by simp [ha, hq]⟩
      have hfresh : nextFreeSpot occ a ∉ occ := by
        rw [nextFreeSpot, dite_eq_left hfree]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hfree)).2.2
      specialize hcard (fun b hb => hle b (List.mem_cons_of_mem _ hb))
      rw [Finset.card_insert_of_notMem hfresh] at hcard
      simp only [List.length_cons]
      omega

/-- Every low spot is requested, and every higher spot is reachable by every car. -/
private theorem spots_surjective_of_cover {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hbound : ∀ i, w i ∈ Finset.Icc 1 n)
    (hcover : ∀ v ∈ Finset.Icc 1 n, ∃ i, w i = v) :
    Function.Surjective (parkSpots (stirlingPref w)) := by
  let prefs := List.ofFn (stirlingPref w)
  have hlen : (parkSpotsFrom prefs ∅).length = 2 * n := by
    rw [← (prefs_le_spots prefs ∅).length_eq, List.length_ofFn]
  intro q
  have hmem : q ∈ parkSpotsFrom prefs ∅ := by
    by_contra hmiss
    obtain ⟨hn, hcard⟩ := missing_spot q prefs ∅ (by simp) hmiss
    by_cases hlow : q.val < n
    · have hq : q.val + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨i, hi⟩ := hcover _ hq
      apply hn (List.mem_ofFn.mpr ⟨i, Fin.ext (Nat.succ.inj ?_)⟩)
      exact (IsAdmissibleLuckySet.pref_val_add_one_of_mem i (hbound i)).trans hi
    · apply Nat.lt_irrefl (2 * n)
      simpa [prefs] using hcard (List.forall_mem_ofFn_iff.mpr (fun i => by
        have := IsAdmissibleLuckySet.pref_val_add_one_of_mem i (hbound i)
        have := (Finset.mem_Icc.mp (hbound i)).2
        change (stirlingPref w i).val ≤ q.val
        omega))
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  exact (List.getD_eq_getElem _ _ hi).trans heq

private theorem letters_covered {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (v : ℕ) (hv : v ∈ Finset.Icc 1 n) : ∃ i, w i = v := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hw.2.1 v hv]; decide)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem spots_surjective {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w) :
    Function.Surjective (parkSpots (stirlingPref w)) :=
  spots_surjective_of_cover hw.1 (letters_covered hw)

/-- A Stirling preference is not greater than the spot assigned by greedy parking. -/
private theorem pref_le_spot {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hbound : ∀ i, w i ∈ Finset.Icc 1 n) (i : Fin (2 * n)) :
    w i ≤ stirlingParkSpot w i := by
  have hpair := prefs_le_spots (List.ofFn (stirlingPref w)) ∅
  have hi : i.val < (List.ofFn (stirlingPref w)).length := by simp
  have hj := hpair.length_eq ▸ hi
  have h := hpair.get hi hj
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta] at h
  rw [← IsAdmissibleLuckySet.pref_val_add_one_of_mem i (hbound i), stirlingParkSpot,
    parkSpots, List.getD_eq_getElem _ _ hj]
  exact Nat.succ_le_succ h

/-- The sum of preferences plus total displacement is the sum of all spots. -/
private theorem displacement_balance {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hbound : ∀ i, w i ∈ Finset.Icc 1 n)
    (hcover : ∀ v ∈ Finset.Icc 1 n, ∃ i, w i = v) :
    stirlingTotalDisplacement w + ∑ i, w i = ∑ i : Fin (2 * n), (1 + i.val) := by
  calc
    stirlingTotalDisplacement w + ∑ i, w i = ∑ i, stirlingParkSpot w i := by
      unfold stirlingTotalDisplacement stirlingDisplacement
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (pref_le_spot hbound i)
    _ = ∑ i : Fin (2 * n), (1 + i.val) := by
      let e := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp
        (spots_surjective_of_cover hbound hcover))
      have sum_spots := e.sum_comp (fun i : Fin (2 * n) => 1 + i.val)
      change (∑ i, (1 + (parkSpots (stirlingPref w) i).val)) = _ at sum_spots
      simpa only [stirlingParkSpot, Nat.add_comm _ 1] using sum_spots

end stirlingTotalDisplacement_eq

/-- **Total displacement of a Stirling permutation.** Let $w = w_1 \cdots w_{2n}$ be a Stirling
permutation of order $n$, read as a parking function of length $2n$. Then the total displacement
of $w$, the sum $d(1) + \dots + d(2n)$ of the displacements of its cars, is $n^2$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 5.3 (`jis-2024-24.6.7-cor-38`). -/
public theorem stirlingTotalDisplacement_eq (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) : stirlingTotalDisplacement w = n ^ 2 := by
  have balance := stirlingTotalDisplacement_eq.displacement_balance hw.1
    (stirlingTotalDisplacement_eq.letters_covered hw)
  -- Group the preferences by letter, each of which occurs twice.
  have hpref : ∑ i, w i = 2 * ∑ j ∈ Finset.range n, (1 + j) := calc
    ∑ i, w i = ∑ v ∈ Finset.Icc 1 n, ∑ i : Fin (2 * n) with w i = v, v :=
      (Finset.sum_fiberwise_of_maps_to' (fun i _ => hw.1 i) id).symm
    _ = 2 * ∑ v ∈ Finset.Icc 1 n, v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by simp [hw.2.1 v hv]
    _ = _ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range (fun v => v)]
      simp
  -- Split the occupied spots into two blocks of length n. Corresponding spots differ by n.
  have hsplit := Finset.sum_range_add (fun j => 1 + j) n n
  rw [← two_mul] at hsplit
  rw [Fin.sum_univ_eq_sum_range, hsplit, hpref] at balance
  simp_rw [← Nat.add_left_comm n 1] at balance
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id] at balance
  rw [sq]
  omega

/-- **Total displacement of a Stirling permutation is invariant under rearrangement.** Let
$w = w_1 \cdots w_{2n}$ be a Stirling permutation of order $n$ and let $\sigma$ be a permutation
of $\{1, \dots, 2n\}$. Read words of length $2n$ as parking functions, and let $d(v)$ denote the
total displacement of a word $v$, the sum of the displacements of its cars. Then the rearranged
word $w \circ \sigma = w_{\sigma(1)} \cdots w_{\sigma(2n)}$ satisfies $d(w \circ \sigma) = d(w)$.

The rearranged word $w \circ \sigma$ need not be a Stirling permutation.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 37 (`jis-2024-24.6.7-lem-37`; Lemma 5.2 in arXiv:2403.03280v1), quoting
Elder, Harris, Kretschmann, and Martínez Mori, Lemma 3.1. -/
public theorem stirlingTotalDisplacement_comp_perm (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (σ : Equiv.Perm (Fin (2 * n))) :
    stirlingTotalDisplacement (w ∘ σ) = stirlingTotalDisplacement w := by
  have hcover := stirlingTotalDisplacement_eq.letters_covered hw
  have original := stirlingTotalDisplacement_eq.displacement_balance hw.1 hcover
  -- Rearrangement preserves the range of preferences, not necessarily the Stirling condition.
  have rearranged := stirlingTotalDisplacement_eq.displacement_balance (w := w ∘ σ)
    (fun i => hw.1 (σ i)) (fun v hv => by
      obtain ⟨i, hi⟩ := hcover v hv
      exact ⟨σ.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩)
  change stirlingTotalDisplacement (w ∘ σ) + (∑ i, w (σ i)) = _ at rearranged
  rw [Equiv.sum_comp σ w] at rearranged
  exact Nat.add_right_cancel (rearranged.trans original.symm)

/-- **Number of cars with zero displacement.** Let $n \ge 1$ and let $w$ be a Stirling
permutation of order $n$, read as a parking function of length $2n$. The number of cars
$i \in \{1, \dots, 2n\}$ with displacement $d(i) = 0$ is at least $1$ and at most $n$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 5.6 (`jis-2024-24.6.7-cor-41`). -/
public theorem stirling_card_zero_displacement (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) :
    1 ≤ (Finset.univ.filter fun i => stirlingDisplacement w i = 0).card ∧
      (Finset.univ.filter fun i => stirlingDisplacement w i = 0).card ≤ n := by
  constructor
  · let first : Fin (2 * n) := ⟨0, by omega⟩
    apply Finset.card_pos.mpr
    refine ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [stirlingDisplacement, stirlingParkSpot, IsAdmissibleLuckySet.parkSpots_first _ first rfl,
      IsAdmissibleLuckySet.pref_val_add_one hw, Nat.sub_self]
  · -- Distinct cars with zero displacement occupy distinct spots in the first half of the lot.
    have hinj := Finite.injective_iff_surjective.mpr
      (stirlingTotalDisplacement_eq.spots_surjective hw)
    calc
      _ ≤ (Finset.range n).card := by
        apply Finset.card_le_card_of_injOn (fun i => (parkSpots (stirlingPref w) i).val)
        · intro i hi
          have hle : stirlingParkSpot w i ≤ w i :=
            Nat.sub_eq_zero_iff_le.mp (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (hle.trans (Finset.mem_Icc.mp (hw.1 i)).2)
        · exact (Fin.val_injective.comp hinj).injOn
      _ = n := Finset.card_range n

namespace ExtremelyLuckyDisplacement

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

/-- A skipped spot was already occupied, either initially or by an earlier car in the list. -/
private theorem skipped_mem {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m)) (q : Fin m)
    (i : ℕ) (hp : l.getD i q ≤ q) (hs : q < (parkSpotsFrom l occ).getD i q) :
    q ∈ occ ∨ ∃ j < i, (parkSpotsFrom l occ).getD j q = q := by
  induction l generalizing occ i with
  | nil => simp [parkSpotsFrom] at hs
  | cons a l ih =>
    cases i with
    | zero =>
      left
      by_contra hq
      have hmem : q ∈ Finset.univ.filter (fun s : Fin m => a ≤ s ∧ s ∉ occ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq⟩
      have hle : nextFreeSpot occ a ≤ q := by
        rw [nextFreeSpot, dite_eq_left ⟨q, hmem⟩]
        exact Finset.min'_le _ _ hmem
      exact (not_lt_of_ge hle) hs
    | succ i =>
      simp only [parkSpotsFrom, List.getD_cons_succ] at hp hs
      rcases ih _ _ hp hs with hq | ⟨j, hj, hq⟩
      · rcases Finset.mem_insert.mp hq with heq | hq
        · exact Or.inr ⟨0, Nat.zero_lt_succ _, heq.symm⟩
        · exact Or.inl hq
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hq⟩

/-- **Distinct parking spots for a Stirling permutation.** When a Stirling permutation of
order $n$ is read as a parking function of length $2n$, its cars park in distinct spots. -/
public theorem spot_injective {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w) :
    Function.Injective (stirlingParkSpot w) := by
  intro i j h
  apply (Finite.surjective_iff_bijective.mp (stirlingTotalDisplacement_eq.spots_surjective hw)).1
  exact Fin.ext (Nat.add_right_cancel h)

/-- For a Stirling permutation read as a parking function, a skipped spot already has an
occupant: if car `i` parks past the spot where car `j` parks, despite preferring that spot or one
before it, then `j` arrived before `i`. -/
public theorem earlier_of_skipped {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w)
    {i j : Fin (2 * n)} (hp : w i ≤ stirlingParkSpot w j)
    (hs : stirlingParkSpot w j < stirlingParkSpot w i) : j < i := by
  let q := parkSpots (stirlingPref w) j
  have hp' : (List.ofFn (stirlingPref w)).getD i.val q ≤ q := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Fin.eta, Fin.le_def]
    rw [← IsAdmissibleLuckySet.pref_val_add_one hw i] at hp
    exact Nat.le_of_add_le_add_right hp
  have hlen : (parkSpotsFrom (List.ofFn (stirlingPref w)) ∅).length = 2 * n := by
    rw [← (stirlingTotalDisplacement_eq.prefs_le_spots _ _).length_eq, List.length_ofFn]
  have hi : i.val < (parkSpotsFrom (List.ofFn (stirlingPref w)) ∅).length := hlen.symm ▸ i.isLt
  have hs' : q < (parkSpotsFrom (List.ofFn (stirlingPref w)) ∅).getD i.val q := by
    rw [List.getD_eq_getElem _ _ hi, Fin.lt_def]
    simpa only [q, stirlingParkSpot, parkSpots, List.getD_eq_getElem _ _ hi,
      Nat.add_lt_add_iff_right] using hs
  rcases skipped_mem (List.ofFn (stirlingPref w)) ∅ q i.val hp' hs' with h | ⟨k, hk, heq⟩
  · simp at h
  · let a : Fin (2 * n) := ⟨k, hk.trans i.isLt⟩
    have hak : k < (parkSpotsFrom (List.ofFn (stirlingPref w)) ∅).length := hk.trans hi
    have ha : stirlingParkSpot w a = stirlingParkSpot w j := by
      rw [stirlingParkSpot, stirlingParkSpot, parkSpots, List.getD_eq_getElem _ _ hak]
      rw [List.getD_eq_getElem _ _ hak] at heq
      exact congrArg (fun s : Fin (2 * n) => s.val + 1) heq
    rw [← spot_injective hw ha]
    exact hk

private theorem spot_le_iff_lucky {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n) (i : Fin (2 * n)) :
    stirlingParkSpot w i ≤ n ↔ stirlingParkSpot w i = w i := by
  let s := Finset.univ.filter (fun j => stirlingParkSpot w j = w j)
  have hc : s.card = n :=
    (Finset.card_image_of_injective s (fun a b h => Fin.ext (Nat.add_right_cancel h))).symm.trans hl
  have hcover : s.image (stirlingParkSpot w) = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      rw [(Finset.mem_filter.mp hj).2]
      exact hw.1 j
    · rw [Finset.card_image_of_injective _ (spot_injective hw), hc, Nat.card_Icc]
      omega
  refine ⟨fun hi => ?_, fun hi => hi ▸ (Finset.mem_Icc.mp (hw.1 i)).2⟩
  have hi' : stirlingParkSpot w i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
    ⟨Nat.succ_pos _, hi⟩
  rw [← hcover] at hi'
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi'
  rw [spot_injective hw hji] at hj
  exact (Finset.mem_filter.mp hj).2

/-- **An upper bound for an earlier car's parking spot.** Let $w$ be a Stirling permutation of
order $n$, read as a parking function of length $2n$. Number cars and spots from $1$, and let
$p(i)$ be the spot where car $i$ parks. For cars $i < j$, if $w_i \le p(j)$, then
$p(i) \le p(j)$: spot $p(j)$ is still free when car $i$ arrives. -/
public theorem spot_le_of_later {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w)
    {i j : Fin (2 * n)} (hij : i < j) (h : w i ≤ stirlingParkSpot w j) :
    stirlingParkSpot w i ≤ stirlingParkSpot w j :=
  le_of_not_gt (fun hs => (not_lt_of_ge hij.le) (earlier_of_skipped hw h hs))

private theorem second_iff_high {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w)
    (hl : (stirlingLuckySet w).card = n) (i : Fin (2 * n)) :
    (∃ j < i, w j = w i) ↔ n < stirlingParkSpot w i := by
  constructor
  · rintro ⟨j, hj, hji⟩
    by_contra! hi
    have hei := (spot_le_iff_lucky hw hl i).mp hi
    have hbound : w j ≤ stirlingParkSpot w i := by rw [hji, hei]
    have hji' := spot_le_of_later hw hj hbound
    have he := le_antisymm hji' (by simpa only [hei, ← hji] using
      stirlingTotalDisplacement_eq.pref_le_spot hw.1 j)
    exact hj.ne (spot_injective hw he)
  · intro hi
    let q := stirlingPref w i
    obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hw q
    have hpj : stirlingParkSpot w j = w i :=
      (congrArg (fun s : Fin (2 * n) => s.val + 1) hj).trans
        (IsAdmissibleLuckySet.pref_val_add_one hw i)
    have hn := (Finset.mem_Icc.mp (hw.1 i)).2
    exact ⟨j, earlier_of_skipped hw hpj.ge (by omega),
      ((spot_le_iff_lucky hw hl j).mp (hpj.le.trans hn)).symm.trans hpj⟩

private theorem spot_eq_at_high {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hh : ∀ i, n < stirlingParkSpot w' i ↔ n < stirlingParkSpot w i) (i : Fin (2 * n)) :
    n < stirlingParkSpot w i → stirlingParkSpot w' i = stirlingParkSpot w i := by
  refine (wellFounded_lt (α := Fin (2 * n))).induction
    (C := fun k => n < stirlingParkSpot w k → stirlingParkSpot w' k = stirlingParkSpot w k) i ?_
  intro i ih hi
  have hi' := (hh i).mpr hi
  -- If one run skips the other's high spot, it occupied it strictly earlier.
  have no_skip (v u : Fin (2 * n) → ℕ) (hv : IsStirlingPermutation n v)
      (hhigh : n < stirlingParkSpot u i)
      (hprev : ∀ j < i, n < stirlingParkSpot v j → stirlingParkSpot v j = stirlingParkSpot u j)
      (hinj : Function.Injective (stirlingParkSpot u)) :
      ¬ stirlingParkSpot u i < stirlingParkSpot v i := by
    intro hs
    obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hv
      (parkSpots (stirlingPref u) i)
    have he : stirlingParkSpot v j = stirlingParkSpot u i :=
      congrArg (fun s : Fin (2 * n) => s.val + 1) hj
    have hb := (Finset.mem_Icc.mp (hv.1 i)).2
    have hj' := earlier_of_skipped hv (i := i) (j := j) (by omega) (by omega)
    exact hj'.ne (hinj (by rw [← hprev j hj' (by omega), he]))
  apply le_antisymm
  · exact le_of_not_gt (no_skip w' w hw' hi
      (fun j hj h => ih j hj ((hh j).mp h)) (spot_injective hw))
  · exact le_of_not_gt (no_skip w w' hw hi'
      (fun j hj h => (ih j hj h).symm) (spot_injective hw'))

private theorem other_occurrence {n : ℕ} {w : Fin (2 * n) → ℕ} (hw : IsStirlingPermutation n w)
    (i : Fin (2 * n)) : ∃ j, w j = w i ∧ j ≠ i := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne (by rw [hw.2.1 _ (hw.1 i)]; decide) i
  exact ⟨j, (Finset.mem_filter.mp hj).2, hne⟩

/-- A discrepancy at a first occurrence forces a larger discrepancy in the same direction. -/
private theorem mismatch_grows {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hsecond : ∀ i, (∃ j < i, w' j = w' i) ↔ ∃ j < i, w j = w i)
    (heq : ∀ i, (∃ j < i, w j = w i) → w' i = w i) {i : Fin (2 * n)} (hi : w i < w' i) :
    ∃ a, w a < w' a ∧ w' i < w' a := by
  have hfirst : ¬ ∃ j < i, w' j = w' i := fun hs => hi.ne (heq i ((hsecond i).mp hs)).symm
  obtain ⟨j, hj, hji⟩ := other_occurrence hw' i
  have hij : i < j := lt_of_le_of_ne (le_of_not_gt (fun h => hfirst ⟨j, h, hj⟩)) hji.symm
  have hsj : ∃ k < j, w k = w j := (hsecond j).mp ⟨i, hij, hj.symm⟩
  have hje := heq j hsj
  obtain ⟨a, haj, ha⟩ := hsj
  have hlabel : w a = w' i := ha.trans (hje.symm.trans hj)
  have hia : i < a := by
    rcases lt_trichotomy a i with h | rfl | h
    · exact (not_lt_of_ge hi.le (by
        simpa only [← ha, hlabel] using hw.2.2 (w j) (hw.1 j) a i j h hij ha rfl)).elim
    · exact (hi.ne hlabel).elim
    · exact h
  have hbig := hw'.2.2 (w' i) (hw'.1 i) i a j hia haj rfl hj
  exact ⟨a, hlabel ▸ hbig, hbig⟩

private theorem le_of_eq_second {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hsecond : ∀ i, (∃ j < i, w' j = w' i) ↔ ∃ j < i, w j = w i)
    (heq : ∀ i, (∃ j < i, w j = w i) → w' i = w i) (i : Fin (2 * n)) : w' i ≤ w i := by
  by_contra! hi
  let s := Finset.univ.filter (fun j => w j < w' j)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s w' hs
  obtain ⟨a, ha, hbig⟩ := mismatch_grows hw hw' hsecond heq (Finset.mem_filter.mp hj).2
  exact (not_lt_of_ge (hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩))) hbig

end ExtremelyLuckyDisplacement

/-- **Basic properties of lucky cars.** Let $n \ge 1$ and let $w$ be a Stirling permutation of
order $n$, read as a parking function of length $2n$. Then (a) car $1$ is lucky; (b) the first
car $i$ with $w_i = 1$ is lucky; (c) the number of lucky cars of $w$ is at least $1$ and at
most $n$.

The hypothesis $n \ge 1$ is added: the only Stirling permutation of order $0$ is the empty
word, which has no cars.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 5 (`jis-2024-24.6.7-lem-5`). -/
public theorem stirlingLuckySet_basic (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) :
    1 ∈ stirlingLuckySet w ∧
      (∀ i : Fin (2 * n), w i = 1 → (∀ j < i, w j ≠ 1) → i.val + 1 ∈ stirlingLuckySet w) ∧
      1 ≤ (stirlingLuckySet w).card ∧ (stirlingLuckySet w).card ≤ n := by
  have hfirst := (IsAdmissibleLuckySet.one_mem_and_two_mul_not_mem n hn _ ⟨w, hw, rfl⟩).1
  refine ⟨hfirst, ?_, Finset.card_pos.mpr ⟨1, hfirst⟩, ?_⟩
  · intro i hi hbefore
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply le_antisymm _ (stirlingTotalDisplacement_eq.pref_le_spot hw.1 i)
    rw [hi]
    by_contra! hspot
    -- Skipping spot 1 would require an earlier car that also prefers spot 1.
    let q : Fin (2 * n) := ⟨0, i.pos⟩
    obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hw q
    have hjspot : stirlingParkSpot w j = 1 := by simp [stirlingParkSpot, hj, q]
    have hjlt : j < i := ExtremelyLuckyDisplacement.earlier_of_skipped hw
      (by rw [hi, hjspot]) (by rwa [hjspot])
    have hjle := stirlingTotalDisplacement_eq.pref_le_spot hw.1 j
    rw [hjspot] at hjle
    exact hbefore j hjlt (le_antisymm hjle (Finset.mem_Icc.mp (hw.1 j)).1)
  · rw [stirlingLuckySet, Finset.card_image_of_injective _ (fun a b h =>
      Fin.ext (Nat.add_right_cancel h))]
    calc
      _ ≤ (Finset.Icc 1 n).card := by
        apply Finset.card_le_card_of_injOn w (fun i _ => hw.1 i)
        intro i hi j hj hij
        exact ExtremelyLuckyDisplacement.spot_injective hw
          ((Finset.mem_filter.mp hi).2.trans (hij.trans (Finset.mem_filter.mp hj).2.symm))
      _ = n := by simp [Nat.card_Icc]

/-- **Characterization of extremely unlucky Stirling permutations.** Let $n \ge 1$ and let $w$
be a Stirling permutation of order $n$, read as a parking function of length $2n$. Then car $1$
is the only lucky car of $w$ if and only if for every $x \in \{2, \dots, n\}$ and every
position $i \le x$, we have $w_i < x$.

The hypothesis $n \ge 1$ is added: the empty word, the only Stirling permutation of order $0$,
has no lucky cars, while the right-hand side holds vacuously.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 11 (p. 7) (`jis-2024-24.6.7-cor-11`). -/
public theorem stirlingLuckySet_eq_singleton_iff (n : ℕ) (hn : 1 ≤ n)
    (w : Fin (2 * n) → ℕ) (hw : IsStirlingPermutation n w) :
    stirlingLuckySet w = {1} ↔
      ∀ x ∈ Finset.Icc 2 n, ∀ i : Fin (2 * n), i.val + 1 ≤ x → w i < x := by
  have bounds (i : Fin (2 * n)) := Finset.mem_Icc.mp (hw.letter_mem_Icc i)
  have le_spot := stirlingTotalDisplacement_eq.pref_le_spot hw.letter_mem_Icc
  have filled (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 2 * n) : ∃ j, stirlingParkSpot w j = q := by
    let s : Fin (2 * n) := ⟨q - 1, by omega⟩
    obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hw s
    refine ⟨j, ?_⟩
    rw [stirlingParkSpot, hj]
    have hs : s.val = q - 1 := rfl
    omega
  -- When earlier cars occupy exactly the initial block, the next free spot is the larger
  -- of the current preference and the first spot beyond that block.
  have step (i : Fin (2 * n)) (earlier : ∀ j < i, stirlingParkSpot w j = j.val + 1) :
      stirlingParkSpot w i = max (w i) (i.val + 1) := by
    apply le_antisymm
    · by_contra! h
      have hq : max (w i) (i.val + 1) ≤ 2 * n := max_le (by have := bounds i; omega) i.isLt
      obtain ⟨j, hj⟩ := filled _ ((Nat.succ_le_succ (Nat.zero_le i.val)).trans (le_max_right ..)) hq
      have hji : j < i := ExtremelyLuckyDisplacement.earlier_of_skipped hw
        (by rw [hj]; exact le_max_left ..) (by rwa [hj])
      have hprev := earlier j hji
      have hjv := Fin.lt_def.mp hji
      have := le_max_right (w i) (i.val + 1)
      omega
    · apply max_le (le_spot i)
      by_contra! h
      have hpos : 1 ≤ stirlingParkSpot w i := (bounds i).1.trans (le_spot i)
      let j : Fin (2 * n) := ⟨stirlingParkSpot w i - 1, by have := i.isLt; omega⟩
      have hj : j.val = stirlingParkSpot w i - 1 := rfl
      have hji : j < i := Fin.lt_def.mpr (by omega)
      apply hji.ne (ExtremelyLuckyDisplacement.spot_injective hw ?_)
      rw [earlier j hji]
      omega
  constructor
  · intro hl
    have only_first (i : Fin (2 * n)) (he : stirlingParkSpot w i = w i) : i.val = 0 := by
      have h : i.val + 1 ∈ stirlingLuckySet w :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      rw [hl, Finset.mem_singleton] at h
      omega
    obtain ⟨j, hj⟩ := filled 1 le_rfl (by omega)
    have hwj : w j = 1 := by have := bounds j; have := le_spot j; omega
    have hj0 := only_first j (hj.trans hwj.symm)
    have first (i : Fin (2 * n)) (hi : i.val = 0) : w i = 1 :=
      (Fin.ext (hi.trans hj0.symm) : i = j).symm ▸ hwj
    have run (i : Fin (2 * n)) : stirlingParkSpot w i = i.val + 1 := by
      induction i using (wellFounded_lt (α := Fin (2 * n))).induction with
      | h i ih =>
        rw [step i ih]
        apply max_eq_right
        by_contra! h
        have he : stirlingParkSpot w i = w i := (step i ih).trans (max_eq_left h.le)
        have hf := first i (only_first i he)
        omega
    intro x hx i hi
    by_cases hzero : i.val = 0
    · rw [first i hzero]
      have := (Finset.mem_Icc.mp hx).1
      omega
    · have hle := le_spot i
      rw [run i] at hle
      have hne : w i ≠ i.val + 1 := fun he => hzero (only_first i ((run i).trans he.symm))
      omega
  · intro hp
    have small (i : Fin (2 * n)) (hi : i.val ≠ 0) : w i < i.val + 1 := by
      by_cases hn' : i.val + 1 ≤ n
      · exact hp _ (Finset.mem_Icc.mpr ⟨by omega, hn'⟩) i le_rfl
      · exact (bounds i).2.trans_lt (by omega)
    have run (i : Fin (2 * n)) : stirlingParkSpot w i = i.val + 1 := by
      induction i using (wellFounded_lt (α := Fin (2 * n))).induction with
      | h i ih =>
        rw [step i ih]
        apply max_eq_right
        by_cases hi : i.val = 0
        · by_cases hn' : 2 ≤ n
          · have := hp 2 (Finset.mem_Icc.mpr ⟨le_rfl, hn'⟩) i (by omega)
            omega
          · have := (bounds i).2
            omega
        · exact (small i hi).le
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have he := (Finset.mem_filter.mp hi).2
      rw [run i] at he
      have hi0 : i.val = 0 := by
        by_contra h
        exact (small i h).ne he.symm
      exact Finset.mem_singleton.mpr (by omega)
    · exact Finset.singleton_subset_iff.mpr (stirlingLuckySet_basic n hn w hw).1

/-- **When the penultimate car is lucky.** Let $n \ge 1$ and let $w = w_1 \cdots w_{2n}$ be a
Stirling permutation of order $n$, read as a parking function of length $2n$. Then car $2n - 1$
is lucky, that is, belongs to the lucky set $\mathrm{Lucky}(w)$, if and only if $w_{2n-1} = 1$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 31 (`jis-2024-24.6.7-thm-31`). -/
public theorem stirling_penultimate_lucky_iff (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n)) (hi : i.val + 1 = 2 * n - 1) :
    2 * n - 1 ∈ stirlingLuckySet w ↔ w i = 1 := by
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hlast : last.val = 2 * n - 1 := rfl
  have hilast : i < last := Fin.lt_def.mpr (by omega)
  have before {j : Fin (2 * n)} (hji : j ≠ i) (hjl : j ≠ last) : j < i := by
    have hj := j.isLt
    have hvi : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hvl : j.val ≠ last.val := fun h => hjl (Fin.ext h)
    exact Fin.lt_def.mpr (by omega)
  rw [← hi]
  constructor
  · intro hl
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hl
    have hki' : k = i := Fin.ext (Nat.add_right_cancel hki)
    subst k
    have hlucky := (Finset.mem_filter.mp hk).2
    have spot_lt {j : Fin (2 * n)} (hj : j < i) (hp : w j ≤ w i) :
        stirlingParkSpot w j < w i := by
      rw [← hlucky] at hp ⊢
      exact lt_of_le_of_ne (ExtremelyLuckyDisplacement.spot_le_of_later hw hj hp)
        (fun h => hj.ne (ExtremelyLuckyDisplacement.spot_injective hw h))
    -- An earlier car with the same preference would have taken this spot.
    have hlast_eq : w last = w i := by
      obtain ⟨j, hj, hji⟩ := ExtremelyLuckyDisplacement.other_occurrence hw i
      by_cases hjl : j = last
      · exact hjl ▸ hj
      · have hlo := stirlingTotalDisplacement_eq.pref_le_spot hw.1 j
        exact (not_lt_of_ge (hj.ge.trans hlo) (spot_lt (before hji hjl) hj.le)).elim
    -- If the preference is above 1, both cars preferring the preceding spot arrive earlier.
    -- Neither can pass the free spot, so both would have to park in its predecessor.
    by_contra hone
    obtain ⟨hpos, hbound⟩ := Finset.mem_Icc.mp (hw.1 i)
    have hprev : w i - 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨a, ha⟩ := stirlingTotalDisplacement_eq.letters_covered hw _ hprev
    obtain ⟨b, hb, hba⟩ := ExtremelyLuckyDisplacement.other_occurrence hw a
    rw [ha] at hb
    have parked {j : Fin (2 * n)} (hj : w j = w i - 1) :
        stirlingParkSpot w j = w i - 1 := by
      have hbefore : j < i := before (j := j) (fun h => by subst j; omega)
        (fun h => by subst j; omega)
      have hlo := stirlingTotalDisplacement_eq.pref_le_spot hw.1 j
      have hhi := spot_lt hbefore (by omega)
      omega
    exact hba (ExtremelyLuckyDisplacement.spot_injective hw ((parked hb).trans (parked ha).symm))
  · intro hone
    -- If the last letter were not 1, its two copies would straddle the penultimate 1.
    have hlast_eq : w last = 1 := by
      by_contra hne
      obtain ⟨j, hj, hjl⟩ := ExtremelyLuckyDisplacement.other_occurrence hw last
      have hji : j ≠ i := fun h => hne (hj.symm.trans (h ▸ hone))
      have hlt := hw.2.2 _ (hw.1 last) j i last (before hji hjl) hilast hj rfl
      rw [hone] at hlt
      exact (not_lt_of_ge (Finset.mem_Icc.mp (hw.1 last)).1) hlt
    refine (stirlingLuckySet_basic n (by omega) w hw).2.1 i hone ?_
    intro j hji hjone
    have hcard := hw.2.1 1 (hone ▸ hw.1 i)
    have hsub : ({j, i, last} : Finset (Fin (2 * n))) ⊆
        Finset.univ.filter (fun k => w k = 1) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [hjone]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [hone]
      obtain rfl := Finset.mem_singleton.mp hk
      simp [hlast_eq]
    have hle := Finset.card_le_card hsub
    simp [hcard, hji.ne, (hji.trans hilast).ne, hilast.ne] at hle

namespace IsAdmissibleLuckySet

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

-- Shift the original alphabet by `d` and append two copies of the new letter `c`.
private def extendWord {n : ℕ} (w : Fin (2 * n) → ℕ) (d c : ℕ) : Fin (2 * (n + 1)) → ℕ :=
  Fin.append (fun i => w i + d) (fun _ : Fin 2 => c)

private theorem isStirlingPermutation_extendWord {n d c : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hd : d ≤ 1) (hc : c ∈ Finset.Icc 1 (n + 1))
    (hfresh : c < 1 + d ∨ n + d < c) : IsStirlingPermutation (n + 1) (extendWord w d c) := by
  have hne (i : Fin (2 * n)) : w i + d ≠ c := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hw.letter_mem_Icc i)
    omega
  apply IsStirlingPermutation.of_count_ofFn
  · intro i
    refine Fin.addCases (motive := fun j => extendWord w d c j ∈ Finset.Icc 1 (n + 1))
      (fun j => ?_) (fun j : Fin 2 => ?_) i
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hw.letter_mem_Icc j)
      rw [show extendWord w d c (j.castAdd 2) = w j + d from Fin.append_left ..]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hj : extendWord w d c (j.natAdd (2 * n)) = c := Fin.append_right ..
      exact hj.symm ▸ hc
  · intro v hv
    rw [extendWord, List.ofFn_fin_append, List.ofFn_const, List.count_append]
    simp only [List.count_replicate, beq_iff_eq]
    by_cases hvc : v = c
    · subst v
      have hzero : (List.ofFn fun i => w i + d).count c = 0 :=
        List.count_eq_zero.mpr fun h => by
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
          exact hne i hi
      simp [hzero]
    · obtain ⟨hcl, hcu⟩ := Finset.mem_Icc.mp hc
      obtain ⟨hvl, hvu⟩ := Finset.mem_Icc.mp hv
      have hsub : v - d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hvd : v - d + d = v := by omega
      have hcount : (List.ofFn fun i => w i + d).count v = 2 := by
        rw [← hvd, List.ofFn_comp' w (· + d),
          List.count_map_of_injective _ (· + d) (fun a b h => Nat.add_right_cancel h),
          hw.count_ofFn, ite_eq_left hsub]
      simp [hcount, Ne.symm hvc]
  · intro a b k hab hbk hak
    -- An equal pair either lies in the old prefix or is the adjacent pair at the end.
    by_cases hprefix : k.val < 2 * n
    · let k' : Fin (2 * n) := ⟨k.val, hprefix⟩
      let b' : Fin (2 * n) := ⟨b.val, (Fin.lt_def.mp hbk).trans hprefix⟩
      let a' : Fin (2 * n) := ⟨a.val, (Fin.lt_def.mp hab).trans b'.isLt⟩
      have ea : a = a'.castAdd 2 := Fin.ext rfl
      have eb : b = b'.castAdd 2 := Fin.ext rfl
      have ek : k = k'.castAdd 2 := Fin.ext rfl
      simp only [ea, ek, extendWord, Fin.append_left] at hak
      have hlt := hw.lt_of_eq_of_between (i := a') (j := b') (k := k') hab hbk
        (Nat.add_right_cancel hak)
      simpa only [ea, eb, extendWord, Fin.append_left] using Nat.add_lt_add_right hlt d
    · by_cases hap : a.val < 2 * n
      · let j : Fin 2 := ⟨k.val - 2 * n, by have := k.isLt; omega⟩
        have ek : k = j.natAdd (2 * n) := Fin.ext (by simp [j]; omega)
        have hk : extendWord w d c k = c := ek.symm ▸ (Fin.append_right ..)
        let i : Fin (2 * n) := ⟨a.val, hap⟩
        have ea : a = i.castAdd 2 := Fin.ext rfl
        exact (hne i (by simpa only [ea, extendWord, Fin.append_left] using hak.trans hk)).elim
      · have hkn := k.isLt
        simp only [Fin.lt_def] at hab hbk
        omega

-- A prefix car keeps its spot, up to the same translation as its preference.
private theorem extendWord_parkSpot {n d c : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w)
    (hv : IsStirlingPermutation (n + 1) (extendWord w d c)) (hd : d ≤ 1) (i : Fin (2 * n)) :
    stirlingParkSpot (extendWord w d c) (i.castAdd 2) = stirlingParkSpot w i + d := by
  let v := extendWord w d c
  change IsStirlingPermutation (n + 1) v at hv
  change stirlingParkSpot v (i.castAdd 2) = stirlingParkSpot w i + d
  induction i using (wellFounded_lt (α := Fin (2 * n))).induction with
  | h i ih =>
    have hvi : v (i.castAdd 2) = w i + d := Fin.append_left ..
    have hOld := stirlingTotalDisplacement_eq.pref_le_spot hw.letter_mem_Icc i
    have hNew := stirlingTotalDisplacement_eq.pref_le_spot hv.letter_mem_Icc (i.castAdd 2)
    rw [hvi] at hNew
    have hBound : stirlingParkSpot w i ≤ 2 * n := (parkSpots (stirlingPref w) i).isLt
    have hPos := (Finset.mem_Icc.mp (hw.letter_mem_Icc i)).1
    apply le_antisymm
    · by_contra! hlt
      -- If the new run passes the translated spot, it must have filled it earlier.
      let q : Fin (2 * (n + 1)) := ⟨stirlingParkSpot w i + d - 1, by omega⟩
      obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hv q
      have hjSpot : stirlingParkSpot v j = stirlingParkSpot w i + d := by
        rw [stirlingParkSpot, hj]
        change stirlingParkSpot w i + d - 1 + 1 = _
        omega
      have hji : j < i.castAdd 2 := ExtremelyLuckyDisplacement.earlier_of_skipped hv
        (by rw [hvi, hjSpot]; omega) (by rwa [hjSpot])
      let j' : Fin (2 * n) := ⟨j.val, (Fin.lt_def.mp hji).trans i.isLt⟩
      have hj' : j'.castAdd 2 = j := Fin.ext rfl
      have hprev := ih j' (show j' < i from hji)
      rw [hj', hjSpot] at hprev
      exact (show j' < i from hji).ne (ExtremelyLuckyDisplacement.spot_injective hw
        (Nat.add_right_cancel hprev).symm)
    · by_contra! hlt
      -- If the new run stops short, the old run must have filled the corresponding spot earlier.
      let q : Fin (2 * n) := ⟨stirlingParkSpot v (i.castAdd 2) - d - 1, by omega⟩
      obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hw q
      have hjSpot : stirlingParkSpot w j + d = stirlingParkSpot v (i.castAdd 2) := by
        rw [stirlingParkSpot, hj]
        change stirlingParkSpot v (i.castAdd 2) - d - 1 + 1 + d = _
        omega
      have hji : j < i := ExtremelyLuckyDisplacement.earlier_of_skipped hw (by omega) (by omega)
      have he := ExtremelyLuckyDisplacement.spot_injective hv ((ih j hji).trans hjSpot)
      exact hji.ne (Fin.ext (congrArg (fun k : Fin (2 * (n + 1)) => k.val) he))

private theorem luckySet_extendWord {n d c : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hv : IsStirlingPermutation (n + 1) (extendWord w d c))
    (hd : d ≤ 1) : stirlingLuckySet (extendWord w d c) =
      if c = 1 then insert (2 * n + 1) (stirlingLuckySet w) else stirlingLuckySet w := by
  let v := extendWord w d c
  change stirlingLuckySet v = _
  have mem_lucky {m : ℕ} (u : Fin (2 * m) → ℕ) (i : Fin (2 * m)) :
      i.val + 1 ∈ stirlingLuckySet u ↔ stirlingParkSpot u i = u i := by
    simp only [stirlingLuckySet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ => (Fin.ext (Nat.add_right_cancel hji) : j = i) ▸ hj,
      fun h => ⟨i, h, rfl⟩⟩
  have in_range {m : ℕ} {u : Fin (2 * m) → ℕ} {a : ℕ} (ha : a ∈ stirlingLuckySet u) :
      1 ≤ a ∧ a ≤ 2 * m := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨Nat.succ_pos _, i.isLt⟩
  have hpen : 2 * n + 1 ∈ stirlingLuckySet v ↔ c = 1 := by
    let i : Fin (2 * (n + 1)) := (0 : Fin 2).natAdd (2 * n)
    have hi : i.val + 1 = 2 * (n + 1) - 1 := by
      simp only [i, Fin.val_natAdd, Fin.val_zero]
      omega
    have he : v i = c := Fin.append_right ..
    rw [show 2 * n + 1 = 2 * (n + 1) - 1 by omega,
      stirling_penultimate_lucky_iff (n + 1) v hv i hi, he]
  have hlast := (one_mem_and_two_mul_not_mem (n + 1) (by omega) _ ⟨v, hv, rfl⟩).2
  ext a
  have hrhs : a ∈ (if c = 1 then insert (2 * n + 1) (stirlingLuckySet w) else
      stirlingLuckySet w) ↔ (a = 2 * n + 1 ∧ c = 1) ∨ a ∈ stirlingLuckySet w := by
    by_cases hc : c = 1 <;> simp [hc]
  rw [hrhs]
  by_cases ha : 1 ≤ a ∧ a ≤ 2 * n
  · let i : Fin (2 * n) := ⟨a - 1, by omega⟩
    have hi : i.val + 1 = a := by simp [i]; omega
    have hi' : (i.castAdd 2).val + 1 = a := hi
    rw [← hi', mem_lucky, hi', ← hi, mem_lucky, hi, or_iff_right (show
      ¬ (a = 2 * n + 1 ∧ c = 1) by omega)]
    change stirlingParkSpot (extendWord w d c) (i.castAdd 2) =
      extendWord w d c (i.castAdd 2) ↔ _
    rw [extendWord_parkSpot hw hv hd,
      show extendWord w d c (i.castAdd 2) = w i + d from Fin.append_left ..,
      Nat.add_right_cancel_iff]
  · rw [or_iff_left (fun h => ha (in_range h))]
    constructor
    · intro h
      obtain ⟨_, htop⟩ := in_range h
      have he : a = 2 * n + 1 := by
        by_contra hne
        have ha' : a = 2 * (n + 1) := by omega
        exact hlast (ha' ▸ h)
      exact ⟨he, hpen.mp (he ▸ h)⟩
    · rintro ⟨rfl, hc⟩
      exact hpen.mpr hc

end IsAdmissibleLuckySet

/-- **Extending admissible lucky sets.** Let $n \ge 1$. If $S$ is an $n$-admissible lucky set,
then both $S$ and $S \cup \{2n + 1\}$ are $(n + 1)$-admissible lucky sets.

The hypothesis $n \ge 1$ is added: the empty set is $0$-admissible but not $1$-admissible.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 23 (`jis-2024-24.6.7-thm-23`). -/
public theorem IsAdmissibleLuckySet.succ (n : ℕ) (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : IsAdmissibleLuckySet n S) :
    IsAdmissibleLuckySet (n + 1) S ∧ IsAdmissibleLuckySet (n + 1) (insert (2 * n + 1) S) := by
  obtain ⟨w, hw, rfl⟩ := hS
  have hlarge := IsAdmissibleLuckySet.isStirlingPermutation_extendWord hw (d := 0)
    (c := n + 1) (by omega) (by simp) (Or.inr (by omega))
  have hsmall := IsAdmissibleLuckySet.isStirlingPermutation_extendWord hw (d := 1)
    (c := 1) (by omega) (by simp) (Or.inl (by omega))
  exact ⟨⟨_, hlarge, by simpa only [ite_eq_right (show n + 1 ≠ 1 by omega)] using
      IsAdmissibleLuckySet.luckySet_extendWord hw hlarge (by omega)⟩,
    ⟨_, hsmall, by simpa using IsAdmissibleLuckySet.luckySet_extendWord hw hsmall (by omega)⟩⟩

/-- **Extremely lucky Stirling permutations are determined by their displacements.** Let $w$ and
$w'$ be Stirling permutations of order $n$, and suppose that $w$ is extremely lucky, that is, its
set $\mathrm{Lucky}(w)$ of lucky cars has exactly $n$ elements. If every car has the same
displacement in $w'$ as in $w$ (that is, $\mathrm{dis}(w') = \mathrm{dis}(w)$), then $w' = w$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 5.8 (`jis-2024-24.6.7-thm-43`). -/
public theorem extremely_lucky_eq_of_displacement_eq (n : ℕ) (w w' : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hl : (stirlingLuckySet w).card = n)
    (hd : ∀ i, stirlingDisplacement w' i = stirlingDisplacement w i) : w' = w := by
  have lucky_iff (i : Fin (2 * n)) :
      stirlingParkSpot w' i = w' i ↔ stirlingParkSpot w i = w i := by
    have hle := stirlingTotalDisplacement_eq.pref_le_spot hw.1 i
    have hle' := stirlingTotalDisplacement_eq.pref_le_spot hw'.1 i
    have eq_iff {a b : ℕ} (h : b ≤ a) : a = b ↔ a - b = 0 :=
      ⟨fun he => Nat.sub_eq_zero_iff_le.mpr he.le,
        fun hz => le_antisymm (Nat.sub_eq_zero_iff_le.mp hz) h⟩
    rw [eq_iff hle', eq_iff hle, ← stirlingDisplacement, ← stirlingDisplacement, hd]
  have hset : stirlingLuckySet w' = stirlingLuckySet w := by
    unfold stirlingLuckySet
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lucky_iff i]
  have hl' : (stirlingLuckySet w').card = n := hset ▸ hl
  have high_iff (i : Fin (2 * n)) : n < stirlingParkSpot w' i ↔ n < stirlingParkSpot w i := by
    rw [← not_le, ← not_le, ExtremelyLuckyDisplacement.spot_le_iff_lucky hw' hl' i,
      ExtremelyLuckyDisplacement.spot_le_iff_lucky hw hl i, lucky_iff i]
  have second_iff (i : Fin (2 * n)) : (∃ j < i, w' j = w' i) ↔ ∃ j < i, w j = w i :=
    (ExtremelyLuckyDisplacement.second_iff_high hw' hl' i).trans ((high_iff i).trans
      (ExtremelyLuckyDisplacement.second_iff_high hw hl i).symm)
  have eq_at_second (i : Fin (2 * n)) (hi : ∃ j < i, w j = w i) : w' i = w i := by
    have hs := ExtremelyLuckyDisplacement.spot_eq_at_high hw hw' high_iff i
      ((ExtremelyLuckyDisplacement.second_iff_high hw hl i).mp hi)
    have h := hd i
    unfold stirlingDisplacement at h
    have hle := stirlingTotalDisplacement_eq.pref_le_spot hw.1 i
    have hle' := stirlingTotalDisplacement_eq.pref_le_spot hw'.1 i
    omega
  funext i
  exact le_antisymm
    (ExtremelyLuckyDisplacement.le_of_eq_second hw hw' second_iff eq_at_second i)
    (ExtremelyLuckyDisplacement.le_of_eq_second hw' hw (fun j => (second_iff j).symm)
      (fun j hj => (eq_at_second j ((second_iff j).mp hj)).symm) i)

/-- **Characterization of extremely lucky Stirling permutations.** Let $w$ be a Stirling
permutation of order $n$, read as a parking function of length $2n$. Then $w$ has exactly $n$
lucky cars if and only if the second occurrences of the letters of $w$ appear in decreasing
order: for all positions $a < b$ such that $w_a$ also occurs before position $a$ and $w_b$ also
occurs before position $b$, we have $w_b < w_a$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Proposition 17, p. 9 (`jis-2024-24.6.7-prop-17`). -/
public theorem stirlingLuckySet_card_eq_iff (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) :
    (stirlingLuckySet w).card = n ↔
      ∀ a b : Fin (2 * n), (∃ c < a, w c = w a) → (∃ c < b, w c = w b) → a < b → w b < w a := by
  have occupant (i : Fin (2 * n)) : ∃ j, stirlingParkSpot w j = w i := by
    obtain ⟨j, hj⟩ := stirlingTotalDisplacement_eq.spots_surjective hw (stirlingPref w i)
    exact ⟨j, (congrArg (fun q : Fin (2 * n) => q.val + 1) hj).trans
      (IsAdmissibleLuckySet.pref_val_add_one hw i)⟩
  constructor
  · intro h a b ha _ hab
    by_contra! hle
    -- A repeated letter parks above n. In particular it skips b's preferred spot, whose
    -- occupant is lucky and therefore has the same preference as b.
    have hhigh := (ExtremelyLuckyDisplacement.second_iff_high hw h a).mp ha
    obtain ⟨j, hj⟩ := occupant b
    have hb := (Finset.mem_Icc.mp (hw.1 b)).2
    have hja : j < a := ExtremelyLuckyDisplacement.earlier_of_skipped hw
      (hj.symm ▸ hle) (by omega)
    have hlow := (ExtremelyLuckyDisplacement.spot_le_iff_lucky hw h j).mp (hj.le.trans hb)
    have hbetween := hw.lt_of_eq_of_between hja hab (hlow.symm.trans hj)
    omega
  · intro hdec
    -- If a first appearance were displaced, its spot would belong to an earlier car with
    -- a smaller preference. Induction makes that car a second appearance, out of order.
    have first_lucky (i : Fin (2 * n)) : (¬ ∃ j < i, w j = w i) → stirlingParkSpot w i = w i := by
      refine (wellFounded_lt (α := Fin (2 * n))).induction
        (C := fun i => (¬ ∃ j < i, w j = w i) → stirlingParkSpot w i = w i) i ?_
      intro i ih hfirst
      by_contra hne
      have hgt := lt_of_le_of_ne (stirlingTotalDisplacement_eq.pref_le_spot hw.1 i) (Ne.symm hne)
      obtain ⟨j, hj⟩ := occupant i
      have hji : j < i := ExtremelyLuckyDisplacement.earlier_of_skipped hw hj.ge (hj ▸ hgt)
      have hs : ∃ c < j, w c = w j := by
        by_contra h
        exact hfirst ⟨j, hji, (ih j hji h).symm.trans hj⟩
      obtain ⟨k, hk, hki⟩ := ExtremelyLuckyDisplacement.other_occurrence hw i
      have hik : i < k := lt_of_le_of_ne (le_of_not_gt fun h => hfirst ⟨k, h, hk⟩) hki.symm
      have hrev := hdec j k hs ⟨i, hik, hk.symm⟩ (hji.trans hik)
      have hle := stirlingTotalDisplacement_eq.pref_le_spot hw.1 j
      omega
    let lucky := Finset.univ.filter fun i => stirlingParkSpot w i = w i
    have hcover : lucky.image w = Finset.Icc 1 n := by
      ext v
      constructor
      · rintro hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact hw.1 i
      · intro hv
        let s := Finset.univ.filter fun i => w i = v
        have hs : s.Nonempty := by
          obtain ⟨i, hi⟩ := stirlingTotalDisplacement_eq.letters_covered hw v hv
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let i := s.min' hs
        have hi : w i = v := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, first_lucky i ?_⟩, hi⟩
        rintro ⟨j, hj, he⟩
        exact hj.not_ge (Finset.min'_le s j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hi⟩))
    have hinj : Set.InjOn w (↑lucky) := by
      intro i hi j hj heq
      exact ExtremelyLuckyDisplacement.spot_injective hw
        ((Finset.mem_filter.mp hi).2.trans (heq.trans (Finset.mem_filter.mp hj).2.symm))
    calc
      (stirlingLuckySet w).card = lucky.card := Finset.card_image_of_injective _
        (fun _ _ h => Fin.ext (Nat.add_right_cancel h))
      _ = (lucky.image w).card := (Finset.card_image_of_injOn hinj).symm
      _ = n := by rw [hcover, Nat.card_Icc]; omega

/-- Let `w` be a Stirling permutation of order `n`. If car $j+1$ is lucky, then
$(j+1) + w_j \le 2n$. -/
public theorem stirling_lucky_position_add_pref_le {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (j : Fin (2 * n)) (hj : j.val + 1 ∈ stirlingLuckySet w) :
    j.val + 1 + w j ≤ 2 * n := by
  classical
  have hspot := mem_stirlingLuckySet_iff.mp hj
  obtain ⟨hpos, htop⟩ := Finset.mem_Icc.mp (hw.1 j)
  let lo := (Finset.Iio j).filter fun i => w i ≤ w j
  let hi := (Finset.Iio j).filter fun i => ¬ w i ≤ w j
  have hlow : lo.card ≤ (Finset.Ico 1 (w j)).card := by
    apply Finset.card_le_card_of_injOn (stirlingParkSpot w) _
      (ExtremelyLuckyDisplacement.spot_injective hw).injOn
    intro i hi
    obtain ⟨hij, hp⟩ := Finset.mem_filter.mp hi
    have hl := Finset.mem_Iio.mp hij
    have hp' : w i ≤ stirlingParkSpot w j := hspot.symm ▸ hp
    have hlt := lt_of_le_of_ne (ExtremelyLuckyDisplacement.spot_le_of_later hw hl hp')
      (fun he => hl.ne (ExtremelyLuckyDisplacement.spot_injective hw he))
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp (hw.1 i)).1.trans
      (stirlingTotalDisplacement_eq.pref_le_spot hw.1 i), hspot ▸ hlt⟩
  have hhigh : hi.card ≤ (Finset.Ioc (w j) n).card * 2 := by
    have hmap : (↑hi : Set (Fin (2 * n))).MapsTo w (Finset.Ioc (w j) n) := by
      intro i h
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge (Finset.mem_filter.mp h).2,
        (Finset.mem_Icc.mp (hw.1 i)).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _v ∈ Finset.Ioc (w j) n, 2 := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hv
        refine le_trans (Finset.card_le_card (s := hi.filter (fun i => w i = v))
          (t := Finset.univ.filter (fun i => w i = v)) ?_)
          (hw.2.1 v (Finset.mem_Icc.mpr ⟨by omega, hu⟩)).le
        intro i h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
      _ = _ := by simp
  have hparts : lo.card + hi.card = (Finset.Iio j).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.Iio j) _
  rw [Fin.card_Iio] at hparts
  rw [Nat.card_Ico] at hlow
  rw [Nat.card_Ioc] at hhigh
  omega

end

end MetaMathlibExt
