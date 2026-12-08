/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtU
public import MathlibExt.NumberTheory.PadovanSequence

/-!
# Compositions fixed by the map U

We characterize the fixed points by their alternating parts and count them by
splitting at the first even-indexed part. The list and finset arguments adapt
those for the map V in `MathlibExt/Combinatorics/Enumerative/ArndtVFixed.lean`.
-/

namespace MetaMathlibExt
namespace arndtU_fixed_iff_and_count

-- A zero-length run would force the second input part to be zero by equality of weights.
-- A run of length at least two would force both input parts to be one, also impossible.
private theorem run_eq_pair {r t a b : ℕ} {ys xs : List ℕ}
    (hb : 0 < b) (ht : 1 < t) (hs : r + t = a + b) :
    List.replicate r 1 ++ t :: ys = a :: b :: xs ↔
      a = 1 ∧ r = 1 ∧ t = b ∧ ys = xs := by
  cases r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq]
    omega
  | succ r =>
    cases r with
    | zero => simp [eq_comm]
    | succ r =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq]
      omega

private theorem fixed_pair {a b : ℕ} {xs : List ℕ} (ha : 0 < a) (hb : 0 < b) :
    arndtU (a :: b :: xs) = a :: b :: xs ↔
      a = 1 ∧ Even b ∧ 2 ≤ b ∧ arndtU xs = xs := by
  rw [arndtU]
  split <;> rename_i hab <;> simp only [List.append_assoc, List.singleton_append]
  · rw [run_eq_pair hb (by omega) (by omega)]
    omega
  · rw [run_eq_pair hb (by omega) (by omega), Nat.even_iff]
    constructor
    · rintro ⟨rfl, hr, he, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩
    · rintro ⟨rfl, he, hb, hxs⟩
      exact ⟨rfl, by omega, by omega, hxs⟩

private theorem fixed_single (a : ℕ) : arndtU [a] = [a] ↔ a = 1 := by
  constructor
  · intro h
    simpa [arndtU] using congrArg List.length h
  · rintro rfl
    rfl

private def Pattern (xs : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < xs.length),
    if i % 2 = 0 then xs[i] = 1 else Even xs[i] ∧ 2 ≤ xs[i]

private theorem pattern_pair (a b : ℕ) (xs : List ℕ) :
    Pattern (a :: b :: xs) ↔ a = 1 ∧ Even b ∧ 2 ≤ b ∧ Pattern xs := by
  constructor
  · intro h
    have ha := h 0 (by simp)
    have hb := h 1 (by simp)
    change a = 1 at ha
    change Even b ∧ 2 ≤ b at hb
    refine ⟨ha, hb.1, hb.2, fun i hi => ?_⟩
    have hp : i.succ.succ % 2 = i % 2 := by omega
    have htail := h i.succ.succ (by simpa using hi)
    have he : (a :: b :: xs)[i.succ.succ]'(by simpa using hi) = xs[i] := rfl
    simpa only [he, hp] using htail
  · rintro ⟨ha, he, hb, ht⟩ (_ | _ | i) hi
    · simpa using ha
    · simpa using And.intro he hb
    · have hp : i.succ.succ % 2 = i % 2 := by omega
      simpa only [List.getElem_cons_succ, hp] using ht i (by simpa using hi)

private theorem fixed_iff_pattern (xs : List ℕ) (hpos : ∀ a ∈ xs, 0 < a) :
    arndtU xs = xs ↔ Pattern xs := by
  induction xs using arndtU.induct with
  | case1 => simp [arndtU, Pattern]
  | case2 a => simp [fixed_single, Pattern]
  | case3 a b xs ih =>
    rw [fixed_pair (hpos a (by simp)) (hpos b (by simp)), pattern_pair,
      ih (fun x hx => hpos x (by simp [hx]))]

private theorem fixed_blocks_iff {n : ℕ} (c : Composition n) :
    arndtU c.blocks = c.blocks ↔ ∀ (i : ℕ) (h : i < c.blocks.length),
      if i % 2 = 0 then c.blocks[i] = 1 else Even c.blocks[i] := by
  rw [fixed_iff_pattern _ (fun _ => c.blocks_pos)]
  constructor
  · intro hp i hi
    have h := hp i hi
    by_cases hi2 : i % 2 = 0 <;> simp only [hi2, ite_true, ite_false] at h ⊢
    · exact h
    · exact h.1
  · intro hp i hi
    have h := hp i hi
    by_cases hi2 : i % 2 = 0 <;> simp only [hi2, ite_true, ite_false] at h ⊢
    · exact h
    · have hpos := c.blocks_pos (List.getElem_mem hi)
      have he := Nat.even_iff.mp h
      exact ⟨h, by omega⟩

private def fixedComps (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c => arndtU c.blocks = c.blocks

private def fixedLists (n : ℕ) : Finset (List ℕ) :=
  (fixedComps n).map ⟨Composition.blocks, fun _ _ => Composition.ext⟩

private theorem mem_fixedLists {xs : List ℕ} {n : ℕ} :
    xs ∈ fixedLists n ↔ xs.sum = n ∧ Pattern xs := by
  simp only [fixedLists, Finset.mem_map, fixedComps, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.blocks_sum, (fixed_iff_pattern _ fun _ => c.blocks_pos).mp hc⟩
  · rintro ⟨hs, hp⟩
    have hpos : ∀ a ∈ xs, 0 < a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have h := hp i hi
      split at h
      · omega
      · exact Nat.zero_lt_of_lt h.2
    exact ⟨⟨xs, fun h => hpos _ h, hs⟩, (fixed_iff_pattern xs hpos).mpr hp, rfl⟩

private theorem exists_pair_of_mem {xs : List ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hx : xs ∈ fixedLists n) : ∃ b ys, xs = 1 :: b :: ys ∧ 2 ≤ b := by
  obtain ⟨hs, hp⟩ := mem_fixedLists.mp hx
  match xs with
  | [] => simp at hs; omega
  | [a] => simp [Pattern] at hp; simp at hs; omega
  | a :: b :: ys =>
    obtain ⟨rfl, _, hb, _⟩ := (pattern_pair ..).mp hp
    exact ⟨b, ys, rfl, hb⟩

private def increaseSecond : List ℕ ↪ List ℕ where
  toFun xs := xs.modify 1 (· + 2)
  inj' := by
    apply Function.LeftInverse.injective (g := fun xs : List ℕ => xs.modify 1 (· - 2))
    intro xs
    simp only [List.modify_modify_eq, Function.comp_def, Nat.add_sub_cancel]
    exact List.modify_id 1 xs

private def prependPair : List ℕ ↪ List ℕ where
  toFun xs := 1 :: 2 :: xs
  inj' := by intro x y; simp

-- The second part is two in the prepended image and at least four in the increased image.
private theorem count_recurrence (n : ℕ) :
    (fixedLists (n + 4)).card = (fixedLists (n + 2)).card + (fixedLists (n + 1)).card := by
  let increased := (fixedLists (n + 2)).map increaseSecond
  let prefixed := (fixedLists (n + 1)).map prependPair
  have hd : Disjoint increased prefixed := by
    apply Finset.disjoint_left.mpr
    intro xs hl hp
    obtain ⟨l, hmem, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (n := n + 2) (by omega) hmem
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hp
    change 1 :: 2 :: z = 1 :: (b + 2) :: ys at hz
    simp only [List.cons.injEq] at hz
    omega
  have hu : fixedLists (n + 4) = increased ∪ prefixed := by
    ext xs
    constructor
    · intro hx
      obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (by omega) hx
      obtain ⟨hs, he, -, hy⟩ : (1 + (b + ys.sum) = n + 4) ∧ Even b ∧ 2 ≤ b ∧ Pattern ys := by
        simpa [mem_fixedLists, pattern_pair] using hx
      by_cases h : b = 2
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨ys, mem_fixedLists.mpr ⟨by omega, hy⟩, rfl⟩)
      · have hEven := Nat.even_iff.mp he
        apply Finset.mem_union_left _ (Finset.mem_map.mpr ⟨1 :: (b - 2) :: ys, ?_, ?_⟩)
        · simp [mem_fixedLists, pattern_pair, Nat.even_iff, hy]
          omega
        · change 1 :: (b - 2 + 2) :: ys = _
          rw [Nat.sub_add_cancel (by omega)]
    · intro hx
      rcases Finset.mem_union.mp hx with hl | hp
      · obtain ⟨l, hmem, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨b, ys, rfl, hb⟩ := exists_pair_of_mem (n := n + 2) (by omega) hmem
        change 1 :: (b + 2) :: ys ∈ fixedLists (n + 4)
        simp only [mem_fixedLists, List.sum_cons, pattern_pair, true_and, Nat.even_iff] at hmem ⊢
        exact ⟨by omega, by omega, by omega, hmem.2.2.2⟩
      · obtain ⟨ys, hy, rfl⟩ := Finset.mem_map.mp hp
        change 1 :: 2 :: ys ∈ fixedLists (n + 4)
        obtain ⟨hs, hy⟩ := mem_fixedLists.mp hy
        simp [mem_fixedLists, pattern_pair, hy, hs]
        omega
  rw [hu, Finset.card_union_of_disjoint hd]
  simp [increased, prefixed]

private theorem small_lists (n : ℕ) (hn : n ≤ 3) :
    fixedLists n = ({[], [1], [1, 2]} : Finset (List ℕ)).filter (·.sum = n) := by
  ext xs
  rw [mem_fixedLists, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨?_, hs⟩
    match xs with
    | [] => simp
    | [a] => simpa [Pattern] using hp
    | a :: b :: ys =>
      obtain ⟨rfl, _, hb, ht⟩ := (pattern_pair ..).mp hp
      simp only [List.sum_cons] at hs
      have hb2 : b = 2 := by omega
      have hempty : ys = [] := by
        cases ys with
        | nil => rfl
        | cons d ds =>
          have hd := ht 0 (by simp)
          simp at hd hs
          omega
      simp [hb2, hempty]
  · rintro ⟨h, hs⟩
    refine ⟨hs, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · simp [Pattern]
    · simp [Pattern]
    · rw [pattern_pair]
      simp [Pattern, Nat.even_iff]

private theorem small_counts :
    (fixedLists 1).card = 1 ∧ (fixedLists 2).card = 0 ∧ (fixedLists 3).card = 1 := by
  simp only [small_lists _ (by decide : 1 ≤ 3), small_lists _ (by decide : 2 ≤ 3),
    small_lists _ (by decide : 3 ≤ 3)]
  decide

private theorem padovan_counts (k : ℕ) : (fixedLists (k + 1)).card = shiftedPadovanSequence k := by
  obtain ⟨h1, h2, h3⟩ := small_counts
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · rw [count_recurrence k, shiftedPadovanSequence_add_three,
        ih (k + 1) (by omega), ih k (by omega)]

end arndtU_fixed_iff_and_count

open arndtU_fixed_iff_and_count

/-- **Compositions fixed by $U$ and their Padovan count.** A composition $(c_1, \dots, c_m)$ of
$n$ is fixed by the map $U$ if and only if $c_i = 1$ for every odd $i$ and $c_i$ is even for
every even $i$. Let $c_U(n)$ be the number of compositions of $n$ fixed by $U$. Then
$c_U(n) = c_U(n - 2) + c_U(n - 3)$ for every $n \ge 4$, $c_U(1) = 1$, $c_U(2) = 0$,
$c_U(3) = 1$, and $c_U(n) = P_{n-1}$ for every $n \ge 1$, where $P$ is the shifted Padovan
sequence, given by $P_0 = 1$, $P_1 = 0$, $P_2 = 1$ and $P_{j+3} = P_{j+1} + P_j$.

Source: Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Compositions*, INTEGERS 26
(2026), Article A64, Proposition 1 (`integers-2026-A64-prop-1`). -/
public theorem arndtU_fixed_iff_and_count :
    (∀ (n : ℕ) (c : Composition n), arndtU c.blocks = c.blocks ↔
      ∀ (i : ℕ) (h : i < c.blocks.length),
        if i % 2 = 0 then c.blocks[i] = 1 else Even c.blocks[i]) ∧
    (∀ n : ℕ, 4 ≤ n →
      (Finset.univ.filter fun c : Composition n => arndtU c.blocks = c.blocks).card =
        (Finset.univ.filter fun c : Composition (n - 2) => arndtU c.blocks = c.blocks).card +
          (Finset.univ.filter fun c : Composition (n - 3) => arndtU c.blocks = c.blocks).card) ∧
    (Finset.univ.filter fun c : Composition 1 => arndtU c.blocks = c.blocks).card = 1 ∧
    (Finset.univ.filter fun c : Composition 2 => arndtU c.blocks = c.blocks).card = 0 ∧
    (Finset.univ.filter fun c : Composition 3 => arndtU c.blocks = c.blocks).card = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (Finset.univ.filter fun c : Composition n => arndtU c.blocks = c.blocks).card =
        shiftedPadovanSequence (n - 1) := by
  have card_lists (n : ℕ) : (fixedLists n).card = (fixedComps n).card := Finset.card_map _
  obtain ⟨h1, h2, h3⟩ := small_counts
  simp only [card_lists] at h1 h2 h3
  refine ⟨fun _ => fixed_blocks_iff, ?_, h1, h2, h3, ?_⟩
  · intro n hn
    change (fixedComps n).card = (fixedComps (n - 2)).card + (fixedComps (n - 3)).card
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega]
    simpa only [card_lists] using count_recurrence k
  · rintro (_ | k) hk
    · omega
    · simpa [card_lists, fixedComps] using padovan_counts k

end MetaMathlibExt
