/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

/-!
# Two-element lucky sets of Stirling permutations

We classify and count two-element lucky sets. We construct the witnesses at the least
possible order, then extend them using stability of admissibility.

## References

* Laura Colmenarejo et al., *On the Lucky and Displacement Statistics of Stirling Permutations*,
  Journal of Integer Sequences 27 (2024), Article 24.6.7, Theorem 32 and Corollary 33 (p. 14).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.pdf
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted (nextFreeSpot parkSpotsFrom parkSpots)

-- Supplying the two positions of each letter lets us verify the multiplicities without
-- counting the entries of a piecewise word by a separate summation.
private theorem stirling_of_positions {n : ℕ} {w : Fin (2 * n) → ℕ}
    (bounds : ∀ a, w a ∈ Finset.Icc 1 n)
    (positions : ∀ v ∈ Finset.Icc 1 n, ∃ a b : Fin (2 * n), a < b ∧
      (∀ i, w i = v ↔ i = a ∨ i = b) ∧ (∀ i, a < i → i < b → v < w i)) :
    IsStirlingPermutation n w := by
  refine ⟨bounds, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, b, hab, fibers, _⟩ := positions v hv
    have he : Finset.univ.filter (fun i => w i = v) = {a, b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, fibers]
    rw [he, Finset.card_pair hab.ne]
  · intro v hv a b c hab hbc ha hc
    obtain ⟨l, r, hlr, fibers, inside⟩ := positions v hv
    rcases (fibers a).mp ha with rfl | rfl <;> rcases (fibers c).mp hc with rfl | rfl
    · exact ((hab.trans hbc).false).elim
    · exact inside b hab hbc
    · exact ((hab.trans (hbc.trans hlr)).false).elim
    · exact ((hab.trans hbc).false).elim

-- If each preference is at most the next index, that index is the next free spot.
private theorem nextFreeSpot_of_prefix {m : ℕ} (occ : Finset (Fin m)) (a : Fin m)
    (s : Fin m) (ha : a ≤ s) (occupied : ∀ q : Fin m, q ∈ occ ↔ q < s) :
    nextFreeSpot occ a = s := by
  let free := Finset.univ.filter (fun q : Fin m => a ≤ q ∧ q ∉ occ)
  have hs : s ∈ free := by simp [free, ha, occupied]
  unfold nextFreeSpot
  rw [dite_eq_left (show free.Nonempty from ⟨s, hs⟩)]
  exact le_antisymm (Finset.min'_le _ _ hs)
    (le_of_not_gt fun h => (Finset.mem_filter.mp (Finset.min'_mem free ⟨s, hs⟩)).2.2
      ((occupied _).mpr h))

private theorem parkSpotsFrom_of_prefix {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m))
    (start j : ℕ) (d : Fin m) (hj : j < l.length) (hfit : start + l.length ≤ m)
    (occupied : ∀ q : Fin m, q ∈ occ ↔ q.val < start)
    (prefs : ∀ i (hi : i < l.length), l[i].val ≤ start + i) :
    ((parkSpotsFrom l occ).getD j d).val = start + j := by
  induction l generalizing occ start j with
  | nil => simp at hj
  | cons a l ih =>
    have hlen : start + l.length + 1 ≤ m := by simpa [Nat.add_assoc] using hfit
    let s : Fin m := ⟨start, by omega⟩
    have ha : a ≤ s := by
      have h := prefs 0 (by simp)
      simpa [Fin.le_def, s] using h
    have head : nextFreeSpot occ a = s := nextFreeSpot_of_prefix occ a s ha occupied
    cases j with
    | zero => simp [parkSpotsFrom, head, s]
    | succ j =>
      rw [parkSpotsFrom, List.getD_cons_succ, head,
        show start + (j + 1) = start + 1 + j by omega]
      refine ih _ (start + 1) j (by simpa using hj) (by omega) ?_ ?_
      · intro q
        rw [Finset.mem_insert, occupied, Fin.ext_iff]
        change q.val = start ∨ q.val < start ↔ q.val < start + 1
        omega
      · intro i hi
        have h := prefs (i + 1) (by simpa using hi)
        simpa [← Nat.add_assoc, Nat.add_right_comm start 1 i] using h

private theorem parkSpot_eq_index {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (prefs : ∀ i, w i ≤ i.val + 1) (i : Fin (2 * n)) :
    stirlingParkSpot w i = i.val + 1 := by
  unfold stirlingParkSpot parkSpots
  congr 1
  simpa only [Nat.zero_add] using
    parkSpotsFrom_of_prefix (List.ofFn (stirlingPref w)) ∅ 0 i.val i (by simp) (by simp)
      (by simp) (fun j hj => by
        rw [List.getElem_ofFn]
        let a : Fin (2 * n) := ⟨j, by simpa using hj⟩
        change (stirlingPref w a).val ≤ 0 + j
        have hb := Finset.mem_Icc.mp (hw.letter_mem_Icc a)
        have hp := prefs a
        change w a ≤ j + 1 at hp
        change (w a - 1) % (2 * n) ≤ 0 + j
        rw [Nat.mod_eq_of_lt (by omega)]
        omega)

private theorem ascendingPairs_singleton (k : ℕ) (hk : 1 ≤ k) :
    IsAdmissibleLuckySet k {1} := by
  let w (i : Fin (2 * k)) := i.val / 2 + 1
  have hw : IsStirlingPermutation k w := by
    apply stirling_of_positions
    · intro i
      exact Finset.mem_Icc.mpr ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
    · intro v hv
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hv
      refine ⟨⟨2 * (v - 1), by omega⟩, ⟨2 * (v - 1) + 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [Fin.lt_def]
      · intro i
        simp only [w, Fin.ext_iff]
        omega
      · intro i ha hb
        simp only [Fin.lt_def] at ha hb
        omega
  refine ⟨w, hw, (stirlingLuckySet_eq_singleton_iff k hk w hw).mpr ?_⟩
  intro x hx i hi
  have hxlo := (Finset.mem_Icc.mp hx).1
  change i.val / 2 + 1 < x
  omega

-- The two copies of k enclose the adjacent copies of 2k. All other letters are
-- adjacent pairs, in increasing order within each of the initial and final blocks.
private def evenWord (k : ℕ) (i : Fin (2 * (2 * k))) : ℕ :=
  if i.val < 2 * k - 2 then i.val / 2 + 1
  else if i.val = 2 * k - 2 ∨ i.val = 2 * k + 1 then k
  else if i.val ≤ 2 * k then 2 * k
  else i.val / 2

private theorem evenWord_stirling (k : ℕ) (hk : 1 ≤ k) :
    IsStirlingPermutation (2 * k) (evenWord k) := by
  apply stirling_of_positions
  · intro i
    rw [Finset.mem_Icc]
    have hi := i.isLt
    unfold evenWord
    split_ifs <;> omega
  · intro v hv
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hv
    have fibers (a b : Fin (2 * (2 * k))) :
        (∀ i, evenWord k i = v ↔ i = a ∨ i = b) ↔
          (∀ i : Fin (2 * (2 * k)), evenWord k i = v ↔ i.val = a.val ∨ i.val = b.val) := by
      simp only [Fin.ext_iff]
    by_cases hsmall : v < k
    · refine ⟨⟨2 * (v - 1), by omega⟩, ⟨2 * (v - 1) + 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [Fin.lt_def]
      · apply (fibers _ _).mpr
        intro i
        dsimp only
        unfold evenWord
        split_ifs <;> omega
      · intro i ha hb
        simp only [Fin.lt_def] at ha hb
        omega
    by_cases heq : v = k
    · subst v
      refine ⟨⟨2 * k - 2, by omega⟩, ⟨2 * k + 1, by omega⟩, ?_, ?_, ?_⟩
      · change 2 * k - 2 < 2 * k + 1
        omega
      · apply (fibers _ _).mpr
        intro i
        dsimp only
        unfold evenWord
        split_ifs <;> omega
      · intro i ha hb
        simp only [Fin.lt_def] at ha hb
        unfold evenWord
        split_ifs <;> omega
    by_cases htop : v = 2 * k
    · subst v
      refine ⟨⟨2 * k - 1, by omega⟩, ⟨2 * k, by omega⟩, ?_, ?_, ?_⟩
      · change 2 * k - 1 < 2 * k
        omega
      · apply (fibers _ _).mpr
        intro i
        have hi := i.isLt
        dsimp only
        unfold evenWord
        split_ifs <;> omega
      · intro i ha hb
        simp only [Fin.lt_def] at ha hb
        omega
    · refine ⟨⟨2 * v, by omega⟩, ⟨2 * v + 1, by omega⟩, ?_, ?_, ?_⟩
      · simp [Fin.lt_def]
      · apply (fibers _ _).mpr
        intro i
        dsimp only
        unfold evenWord
        split_ifs <;> omega
      · intro i ha hb
        simp only [Fin.lt_def] at ha hb
        omega

private theorem evenWord_pair (k : ℕ) (hk : 1 ≤ k) :
    IsAdmissibleLuckySet (2 * k) {1, 2 * k} := by
  have hw := evenWord_stirling k hk
  have hp (i : Fin (2 * (2 * k))) : evenWord k i ≤ i.val + 1 := by
    unfold evenWord
    split_ifs <;> omega
  have hl (i : Fin (2 * (2 * k))) :
      i.val + 1 ∈ stirlingLuckySet (evenWord k) ↔ i.val + 1 = 1 ∨ i.val + 1 = 2 * k := by
    rw [mem_stirlingLuckySet_iff, parkSpot_eq_index hw hp]
    unfold evenWord
    split_ifs <;> omega
  refine ⟨_, hw, ?_⟩
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (hl i).mp (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · intro ha
    have hpos : 0 < a := by omega
    have ht : a - 1 < 2 * (2 * k) := by omega
    let i : Fin (2 * (2 * k)) := ⟨a - 1, ht⟩
    have he : i.val + 1 = a := by dsimp [i]; omega
    rw [← he] at ha ⊢
    exact (hl i).mpr ha

private theorem admissible_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {S : Finset ℕ}
    (hS : IsAdmissibleLuckySet m S) : IsAdmissibleLuckySet n S := by
  induction n, hmn using Nat.le_induction with
  | base => exact hS
  | succ n hmn ih => exact (IsAdmissibleLuckySet.succ n (hm.trans hmn) S ih).1

private theorem luckyNumber_bounds {n x : ℕ} {w : Fin (2 * n) → ℕ}
    (hx : x ∈ stirlingLuckySet w) : 1 ≤ x ∧ x ≤ 2 * n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨Nat.succ_pos _, i.isLt⟩

/-- **Admissible lucky sets with two elements.** Let $n$, $h$ and $i$ be natural numbers with
$h < i \le 2n$. The set $\{h, i\}$ is an $n$-admissible lucky set if and only if $h = 1$ and
either $i > n$ and $i$ is odd, or $i \le n$.

The bound $i \le 2n$ is the paper's standing assumption that lucky sets lie in
$\{1, \dots, 2n\}$; without it $\{1, 2n + 1\}$ would satisfy the right-hand side.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 4.1 (`jis-2024-24.6.7-thm-32`). -/
public theorem isAdmissibleLuckySet_pair_iff (n h i : ℕ) (hhi : h < i) (hi : i ≤ 2 * n) :
    IsAdmissibleLuckySet n {h, i} ↔ h = 1 ∧ (n < i ∧ Odd i ∨ i ≤ n) := by
  constructor
  · rintro ⟨w, hw, hset⟩
    have hn : 1 ≤ n := by omega
    obtain ⟨hfirst, hfirstOne, _, _⟩ := stirlingLuckySet_basic n hn w hw
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hfirst
    have hpos : 1 ≤ h := (luckyNumber_bounds (w := w) (by simp [hset])).1
    have hh : h = 1 := by rcases hfirst with he | he <;> omega
    subst h
    refine ⟨rfl, ?_⟩
    by_cases hni : i ≤ n
    · exact Or.inr hni
    · refine Or.inl ⟨by omega, ?_⟩
      have hipos : 0 < i := by omega
      let j : Fin (2 * n) := ⟨i - 1, by omega⟩
      have hj : j.val + 1 = i := by dsimp [j]; omega
      have hjl : i ∈ stirlingLuckySet w := by simp [hset]
      have hcard : ((stirlingLuckySet w).filter (· < i)).card = 1 := by
        simp [hset, Finset.filter_insert, hhi, Finset.filter_singleton]
      have hzero : w ⟨0, j.pos⟩ ≠ 1 := by
        intro he
        obtain ⟨hl, hu⟩ := stirling_second_lucky_pref n w hw i hjl hcard j hj he
        exact hni (hl.trans hu)
      -- The first car preferring spot 1 is lucky, and it cannot be car 1.
      let ones := Finset.univ.filter (fun a : Fin (2 * n) => w a = 1)
      have hone : ones.Nonempty := Finset.card_pos.mp (by
        change 0 < (Finset.univ.filter fun a => w a = 1).card
        rw [hw.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)]
        decide)
      let a := ones.min' hone
      have ha : w a = 1 := (Finset.mem_filter.mp (Finset.min'_mem ones hone)).2
      have hbefore (b : Fin (2 * n)) (hb : b < a) : w b ≠ 1 := fun he =>
        (not_lt_of_ge (Finset.min'_le ones b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))) hb
      have haLucky := hfirstOne a ha hbefore
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at haLucky
      have haidx : a.val + 1 = i := haLucky.resolve_left fun he => by
        have ha0 : a.val = 0 := by omega
        have e : a = ⟨0, j.pos⟩ := Fin.ext ha0
        exact hzero (e ▸ ha)
      rw [← haidx]
      apply stirling_odd_of_lt_all_before n w hw a
      intro b hb
      have hpos := (Finset.mem_Icc.mp (hw.letter_mem_Icc b)).1
      have hne := hbefore b hb
      omega
  · rintro ⟨rfl, hr⟩
    by_cases ho : Odd i
    · obtain ⟨k, hk⟩ := ho
      have hkpos : 1 ≤ k := by omega
      have hkn : k + 1 ≤ n := by omega
      have hs := (IsAdmissibleLuckySet.succ k hkpos {1} (ascendingPairs_singleton k hkpos)).2
      have he : insert (2 * k + 1) ({1} : Finset ℕ) = {1, i} := by
        ext a
        simp [hk, Nat.two_mul, or_comm]
      exact admissible_mono (by omega) hkn (he ▸ hs)
    · have hin : i ≤ n := hr.resolve_left fun h => ho h.2
      have he : Even i := Nat.not_odd_iff_even.mp ho
      obtain ⟨k, hk⟩ := he
      have hkpos : 1 ≤ k := by omega
      have hkn : 2 * k ≤ n := by omega
      have hs := admissible_mono (by omega) hkn (evenWord_pair k hkpos)
      simpa only [hk, Nat.two_mul] using hs

private theorem ceil_half_pred (n : ℕ) (hn : 1 ≤ n) :
    ⌈((n - 1 : ℕ) : ℚ) / 2⌉₊ = n / 2 := by
  let m : ℕ := n - 1
  let c : ℕ := ⌈(m : ℚ) / 2⌉₊
  change c = n / 2
  have hm : m = n - 1 := rfl
  have hupper : m ≤ 2 * (n / 2) := by omega
  have hupperQ : (m : ℚ) ≤ 2 * ((n / 2 : ℕ) : ℚ) := by exact_mod_cast hupper
  have hle : c ≤ n / 2 := Nat.ceil_le.mpr ((div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).2
    (by simpa only [mul_comm] using hupperQ))
  have hself : (m : ℚ) / 2 ≤ (c : ℚ) := Nat.ceil_le.mp (le_rfl : c ≤ c)
  have hlower : m ≤ 2 * c := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).1 hself
    rw [mul_comm] at h
    exact_mod_cast h
  omega

/-- **Counting admissible lucky sets with two elements.** For every integer $n \ge 1$, the number
of $n$-admissible lucky sets with exactly two elements is $n - 1 + \lceil (n - 1)/2 \rceil$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 4.2 (`jis-2024-24.6.7-cor-33`). -/
public theorem ncard_admissibleLuckySet_card_two (n : ℕ) (hn : 1 ≤ n) :
    {S : Finset ℕ | IsAdmissibleLuckySet n S ∧ S.card = 2}.ncard =
      n - 1 + ⌈((n - 1 : ℕ) : ℚ) / 2⌉₊ := by
  let t := (n + 1) / 2
  have ht : t = (n + 1) / 2 := rfl
  have hsplit : t + n / 2 = n := by omega
  let pair (i : ℕ) : Finset ℕ := {1, i}
  let low (k : ℕ) := pair (k + 2)
  let high (k : ℕ) := pair (2 * (t + k) + 1)
  let A := (Finset.range (n - 1)).image low
  let B := (Finset.range (n / 2)).image high
  have endpoint {a b : ℕ} (ha : 1 < a) (e : pair a = pair b) : a = b := by
    have hm : a ∈ pair b := e ▸ (by simp [pair] : a ∈ pair a)
    have h : a = 1 ∨ a = b := by simpa only [pair, Finset.mem_insert, Finset.mem_singleton] using hm
    exact h.resolve_left ha.ne'
  have hlo : Function.Injective low := by
    intro a b e
    change pair (a + 2) = pair (b + 2) at e
    have he := endpoint (by omega) e
    omega
  have hhi : Function.Injective high := by
    intro a b e
    change pair (2 * (t + a) + 1) = pair (2 * (t + b) + 1) at e
    have he := endpoint (by omega) e
    omega
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro S ha hb
    obtain ⟨a, haRange, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp hb
    have ha' := Finset.mem_range.mp haRange
    change pair (2 * (t + b) + 1) = pair (a + 2) at e
    have he := endpoint (by omega) e
    omega
  have toUnion {i : ℕ} (hadm : IsAdmissibleLuckySet n (pair i)) (hne : i ≠ 1) :
      pair i ∈ A ∪ B := by
    have ⟨w, _, hw⟩ := hadm
    obtain ⟨hpos, hcap⟩ := luckyNumber_bounds (w := w) (by simp [hw, pair] : i ∈ stirlingLuckySet w)
    have hgt : 1 < i := by omega
    rcases ((isAdmissibleLuckySet_pair_iff n 1 i hgt hcap).mp hadm).2 with ⟨hni, hodd⟩ | hsmall
    · obtain ⟨j, hj⟩ := hodd
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨j - t, Finset.mem_range.mpr (by omega), ?_⟩))
      change pair (2 * (t + (j - t)) + 1) = pair i
      exact congrArg pair (by omega)
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i - 2, Finset.mem_range.mpr (by omega), ?_⟩))
      change pair (i - 2 + 2) = pair i
      exact congrArg pair (by omega)
  have ofEndpoint (i : ℕ) (hgt : 1 < i) (hcap : i ≤ 2 * n)
      (hc : n < i ∧ Odd i ∨ i ≤ n) : IsAdmissibleLuckySet n (pair i) ∧ (pair i).card = 2 :=
    ⟨(isAdmissibleLuckySet_pair_iff n 1 i hgt hcap).mpr ⟨rfl, hc⟩, Finset.card_pair hgt.ne⟩
  -- The possible second lucky cars form a lower interval and an upper odd interval.
  have hset : {S : Finset ℕ | IsAdmissibleLuckySet n S ∧ S.card = 2} =
      (↑(A ∪ B) : Set (Finset ℕ)) := by
    ext S
    change (IsAdmissibleLuckySet n S ∧ S.card = 2) ↔ S ∈ A ∪ B
    constructor
    · rintro ⟨hadm, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hfirst := (IsAdmissibleLuckySet.one_mem_and_two_mul_not_mem n hn _ hadm).1
      rw [Finset.mem_insert, Finset.mem_singleton] at hfirst
      rcases hfirst with h | h
      · subst a
        exact toUnion hadm hab.symm
      · subst b
        rw [Finset.pair_comm] at hadm ⊢
        exact toUnion hadm hab
    · intro hm
      rcases Finset.mem_union.mp hm with ha | hb
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
        have hk' := Finset.mem_range.mp hk
        exact ofEndpoint (k + 2) (by omega) (by omega) (Or.inr (by omega))
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
        have hk' := Finset.mem_range.mp hk
        exact ofEndpoint (2 * (t + k) + 1) (by omega) (by omega)
          (Or.inl ⟨by omega, ⟨t + k, by omega⟩⟩)
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
  change ((Finset.range (n - 1)).image low).card + ((Finset.range (n / 2)).image high).card = _
  rw [Finset.card_image_of_injective _ hlo, Finset.card_image_of_injective _ hhi]
  simp only [Finset.card_range, ceil_half_pred n hn]

-- Each bulk block contains adjacent pairs. The two 1s enclose the second bulk block and both 2s.
private def threeLuckyWord (k : ℕ) (i : Fin (2 * (2 * k))) : ℕ :=
  if i.val < 2 * k - 2 then i.val / 2 + 3
  else if i.val = 2 * k - 2 ∨ i.val = 4 * k - 1 then 1
  else if i.val < 4 * k - 3 then (i.val + 1) / 2 + 2
  else 2

private theorem threeLucky_stirling (k : ℕ) (hk : 2 ≤ k) :
    IsStirlingPermutation (2 * k) (threeLuckyWord k) := by
  apply stirling_of_positions
  · intro i
    have h := i.isLt
    unfold threeLuckyWord
    split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro v hv
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hv
    have fibers (a b : Fin (2 * (2 * k))) :
        (∀ i, threeLuckyWord k i = v ↔ i = a ∨ i = b) ↔
        (∀ i : Fin (2 * (2 * k)), threeLuckyWord k i = v ↔ i.val = a.val ∨ i.val = b.val) := by
      simp only [Fin.ext_iff]
    by_cases h₁ : v = 1
    · subst v
      refine ⟨⟨2 * k - 2, by omega⟩, ⟨4 * k - 1, by omega⟩, by simp [Fin.lt_def]; omega, ?_, ?_⟩
      · apply (fibers _ _).mpr
        intro i; have := i.isLt; dsimp only; unfold threeLuckyWord; split_ifs <;> omega
      · intro i ha hb; change 2 * k - 2 < i.val at ha; change i.val < 4 * k - 1 at hb
        unfold threeLuckyWord; split_ifs <;> omega
    by_cases h₂ : v = 2
    · subst v
      refine ⟨⟨4 * k - 3, by omega⟩, ⟨4 * k - 2, by omega⟩, by simp [Fin.lt_def]; omega, ?_, ?_⟩
      · apply (fibers _ _).mpr
        intro i; have := i.isLt; dsimp only; unfold threeLuckyWord; split_ifs <;> omega
      · intro i ha hb; change 4 * k - 3 < i.val at ha; change i.val < 4 * k - 2 at hb; omega
    by_cases hvk : v ≤ k + 1
    · refine ⟨⟨2 * v - 6, by omega⟩, ⟨2 * v - 5, by omega⟩, by simp [Fin.lt_def]; omega, ?_, ?_⟩
      · apply (fibers _ _).mpr
        intro i; have := i.isLt; dsimp only; unfold threeLuckyWord; split_ifs <;> omega
      · intro i ha hb; change 2 * v - 6 < i.val at ha; change i.val < 2 * v - 5 at hb; omega
    · refine ⟨⟨2 * v - 5, by omega⟩, ⟨2 * v - 4, by omega⟩, by simp [Fin.lt_def]; omega, ?_, ?_⟩
      · apply (fibers _ _).mpr
        intro i; have := i.isLt; dsimp only; unfold threeLuckyWord; split_ifs <;> omega
      · intro i ha hb; change 2 * v - 5 < i.val at ha; change i.val < 2 * v - 4 at hb; omega

-- Zero-based parking spots: the first block starts at 2, then the first 1 fills spot 0;
-- the first 2 fills spot 1, and the last two cars finish the row.
private def threeLuckySpot (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * (2 * k))) : Fin (2 * (2 * k)) :=
  ⟨if i.val < 2 * k - 2 then i.val + 2 else if i.val = 2 * k - 2 then 0
   else if i.val < 4 * k - 3 then i.val + 1 else if i.val = 4 * k - 3 then 1 else i.val,
   by have := i.isLt; split_ifs <;> omega⟩

private theorem threeLucky_exists (k : ℕ) (hk : 2 ≤ k) :
    IsAdmissibleLuckySet (2 * k) {1, 2 * k - 1, 4 * k - 2} := by
  let w := threeLuckyWord k
  let p := threeLuckySpot k hk
  have hgreedy (i : Fin (2 * (2 * k))) :
      (w i - 1) % (2 * (2 * k)) ≤ (p i).val ∧ (∀ j < i, p j ≠ p i) ∧
      ∀ q : Fin (2 * (2 * k)), (w i - 1) % (2 * (2 * k)) ≤ q.val → q < p i → ∃ j < i, p j = q := by
    have hi := i.isLt
    have hbounds := Finset.mem_Icc.mp ((threeLucky_stirling k hk).1 i)
    change 1 ≤ w i ∧ w i ≤ 2 * k at hbounds
    rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [w, p, threeLuckyWord, threeLuckySpot]; split_ifs <;> omega
    · intro j hj he
      have hj' := Fin.lt_def.mp hj
      have hh := congrArg Fin.val he
      dsimp only [p, threeLuckySpot] at hh; split_ifs at hh <;> omega
    · intro q hpq hqi
      have hq := q.isLt
      have hqi' := Fin.lt_def.mp hqi
      -- The inverse assignment is piecewise affine on the five ranges of spots.
      let b : ℕ := if q.val = 0 then 2 * k - 2 else if q.val = 1 then 4 * k - 3
        else if q.val < 2 * k then q.val - 2 else if q.val < 4 * k - 2 then q.val - 1 else q.val
      have hb : b < 2 * (2 * k) := by dsimp only [b]; split_ifs <;> omega
      let j : Fin (2 * (2 * k)) := ⟨b, hb⟩
      have hval : (p j).val = q.val := by
        dsimp only [p, j, threeLuckySpot, b]; split_ifs <;> omega
      refine ⟨j, ?_, Fin.ext hval⟩
      change b < i.val
      dsimp only [p, threeLuckySpot] at hqi'
      dsimp only [w, threeLuckyWord] at hpq
      dsimp only [b]
      split_ifs at * <;> omega
  apply (stirlingLuckySet_of_greedy_assignment (threeLucky_stirling k hk) p _ hgreedy ?_).2
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, he, rfl⟩; have := i.isLt
    dsimp only [p, threeLuckySpot, threeLuckyWord] at he
    split_ifs at he <;> omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_, rfl⟩
      simp [p, threeLuckySpot, threeLuckyWord, show 1 < k by omega]
    · refine ⟨⟨2*k-2, by omega⟩, ?_, by dsimp; omega⟩
      dsimp [p, threeLuckySpot, threeLuckyWord]; split_ifs <;> omega
    · refine ⟨⟨4*k-3, by omega⟩, ?_, by dsimp; omega⟩
      dsimp [p, threeLuckySpot, threeLuckyWord]; split_ifs <;> omega

/-- **When $\{1, n - 1, 2n - 2\}$ is an admissible lucky set.** For every integer $n \ge 4$, the
set $\{1, n - 1, 2n - 2\}$ is an $n$-admissible lucky set if and only if $n$ is even.

As printed the claim covers all $n$, but it fails at $n = 3$: $w = 133221$ is a Stirling
permutation of order $3$ with $\mathrm{Lucky}(w) = \{1, 2, 4\} = \{1, n - 1, 2n - 2\}$ (its cars
park in spots $1, 3, 4, 2, 5, 6$). The paper's proof assumes $n > 3$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Proposition 35 (`jis-2024-24.6.7-prop-35`). -/
public theorem isAdmissibleLuckySet_one_pred_two_mul_sub_two_iff (n : ℕ) (hn : 4 ≤ n) :
    IsAdmissibleLuckySet n {1, n - 1, 2 * n - 2} ↔ Even n := by
  constructor
  · rintro ⟨w, hw, hset⟩
    have hsecond : n - 1 ∈ stirlingLuckySet w := by simp [hset]
    have hrank : ((stirlingLuckySet w).filter (· < n - 1)).card = 1 := by
      simp [hset, Finset.filter_insert, Finset.filter_singleton, show 1 < n - 1 by omega,
        show ¬ 2 * n - 2 < n - 1 by omega]
    let lastLucky : Fin (2 * n) := ⟨2 * n - 3, by omega⟩
    have hlval : lastLucky.val + 1 = 2 * n - 2 := by dsimp [lastLucky]; omega
    have hlucky : lastLucky.val + 1 ∈ stirlingLuckySet w := by rw [hlval, hset]; simp
    have hsmall := stirling_lucky_position_add_pref_le hw lastLucky hlucky
    rw [hlval] at hsmall
    have hlast := mem_stirlingLuckySet_iff.mp hlucky
    let zero : Fin (2 * n) := ⟨0, by omega⟩
    have hfirst : w zero ≠ 1 := by
      intro hone
      let j : Fin (2 * n) := ⟨w lastLucky - 1, by omega⟩
      have hj : j.val = w lastLucky - 1 := rfl
      have hpos := (Finset.mem_Icc.mp (hw.1 lastLucky)).1
      have hblock : stirlingParkSpot w j = w lastLucky := by
        by_cases hz : j.val = 0
        · have hjz : j = zero := Fin.ext hz
          have hl := (stirlingLuckySet_basic n (by omega) w hw).1
          have h₁ : stirlingParkSpot w zero = w zero := mem_stirlingLuckySet_iff.mp (by exact hl)
          rw [hjz, h₁, hone]; omega
        · have h := stirlingParkSpot_before_second_lucky n w hw (n-1) hsecond hrank j
            (by omega) (by omega)
          have he : (⟨0, j.pos⟩ : Fin (2 * n)) = zero := rfl
          rw [he, hone] at h; omega
      have heq := ExtremelyLuckyDisplacement.spot_injective hw (hblock.trans hlast.symm)
      have := congrArg Fin.val heq; omega
    let ones := Finset.univ.filter fun j : Fin (2 * n) => w j = 1
    have hne : ones.Nonempty := Finset.card_pos.mp (by
      change 0 < (Finset.univ.filter fun i => w i = 1).card
      rw [hw.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]; decide)
    let i := ones.min' hne
    have hi : w i = 1 := (Finset.mem_filter.mp (Finset.min'_mem ones hne)).2
    have hbefore (j) (hj : j < i) : w j ≠ 1 := fun hjw =>
      (not_lt_of_ge (Finset.min'_le ones j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw⟩))) hj
    have hodd := stirling_odd_of_lt_all_before n w hw i (fun j hj => by
      have := (Finset.mem_Icc.mp (hw.1 j)).1; have := hbefore j hj; omega)
    have hcar := (stirlingLuckySet_basic n (by omega) w hw).2.1 i hi hbefore
    rw [hset] at hcar
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcar
    rcases hcar with h | h | h
    · exact (hfirst ((show i = zero from Fin.ext (by change i.val = 0; omega)) ▸ hi)).elim
    · obtain ⟨m, hm⟩ := hodd; exact ⟨m+1, by omega⟩
    · obtain ⟨m, hm⟩ := hodd; omega
  · rintro ⟨k, rfl⟩
    simpa only [← two_mul, show 2 * (2 * k) = 4 * k by omega] using threeLucky_exists k (by omega)

end MetaMathlibExt
