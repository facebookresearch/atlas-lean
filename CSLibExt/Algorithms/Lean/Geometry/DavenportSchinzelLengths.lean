/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Lengths of Davenport–Schinzel sequences

The extremal length `λₛ(n)` of order-`s` Davenport–Schinzel sequences over `n` symbols is
superadditive in `n`, and `λ₁(n) = n` and `λ₂(n) = 2n - 1` for every `n ≥ 1`.

## Main results

* `extremalLength_add_extremalLength_le`: `λₛ(m) + λₛ(n) ≤ λₛ(m + n)`.
* `extremalLength_one_and_two`: `λ₁(n) = n` and `λ₂(n) = 2n - 1`.

## Implementation notes

* Superadditivity: a longest sequence over the first `m` of `m + n` symbols (`Fin.castAdd`),
  followed by a longest sequence over the last `n` symbols (`Fin.natAdd`), is a sequence over
  `m + n` symbols. An alternation of two symbols of the concatenation starts `a, b, a`, so it does
  not cross from one half to the other, and lies in one of the halves.
* Order one: a repeated symbol `a` gives a subsequence `a, b, a`, where `b` follows the first `a`.
  So a sequence of order one has distinct entries, and the list of all symbols attains `n`.
* Order two: in a nonempty sequence, the symbol at the head, if it reappears, encloses a nonempty
  segment whose symbols occur nowhere else, and that segment contains a symbol occurring once.
  Deleting a symbol occurring once, and one of its two neighbors when they are equal, leaves a
  sequence of order two with one symbol fewer and at most two entries fewer, so a nonempty
  sequence with `k` distinct symbols has at most `2k - 1` entries. The sequence
  `0, 1, 0, 2, …, 0, n - 1, 0` attains `2n - 1`.

## References

* *Computational Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, as posted by the
  course (the version read): Definition 12.1 and Proposition 12.2 (p. 136), Lemma 12.5 (p. 137)
  and Exercise 12.6 (p. 139).
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
* Dan Halperin and Micha Sharir, *Arrangements*, Chapter 28 of the *Handbook of Discrete and
  Computational Geometry*, 3rd ed., CRC Press, 2017, §28.10 (not read).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

/-! ### Alternations -/

-- The alternating pattern of order `s` on two symbols, mapped entrywise.
private theorem map_pattern {α β : Type*} (f : α → β) (a b : α) (s : ℕ) :
    (((List.replicate (s + 2) [a, b]).flatten).take (s + 2)).map f =
      ((List.replicate (s + 2) [f a, f b]).flatten).take (s + 2) := by
  simp [List.map_take, List.map_flatten, List.map_replicate]

-- Every entry of the alternating pattern is one of its two symbols.
private theorem mem_pattern {α : Type*} {a b x : α} {s : ℕ}
    (hx : x ∈ ((List.replicate (s + 2) [a, b]).flatten).take (s + 2)) : x = a ∨ x = b := by
  have h := List.mem_of_mem_take hx
  simp only [List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := h
  simpa using hl

-- For a positive order, the alternating pattern starts with `a, b, a`.
private theorem sublist_pattern {α : Type*} (a b : α) {s : ℕ} (hs : 1 ≤ s) :
    [a, b, a].Sublist (((List.replicate (s + 2) [a, b]).flatten).take (s + 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [show t + 1 + 2 = t + 1 + 1 + 1 from rfl, List.replicate_succ, List.replicate_succ]
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.take_succ_cons]
  exact (((List.nil_sublist _).cons_cons a).cons_cons b).cons_cons a

/-! ### Concatenation -/

-- Davenport–Schinzel sequences stay Davenport–Schinzel under an injective map of the symbols.
private theorem isDavenportSchinzel_map {m k s : ℕ} {f : Fin m → Fin k}
    (hf : Function.Injective f) (hk : 1 ≤ k) {xs : List (Fin m)}
    (h : IsDavenportSchinzel s xs) : IsDavenportSchinzel s (xs.map f) := by
  obtain ⟨-, hs, hc, hab⟩ := h
  refine ⟨hk, hs, (List.isChain_map f).2 (hc.imp fun a b hne => hf.ne hne), fun a b hne hsub => ?_⟩
  have hsub' := (sublist_pattern a b hs).trans hsub
  obtain ⟨a', -, rfl⟩ := List.mem_map.1 (hsub'.subset (by simp : a ∈ [a, b, a]))
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 (hsub'.subset (by simp : b ∈ [f a', b, f a']))
  rw [← map_pattern] at hsub
  obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.1 hsub
  have heq' := (List.map_injective_iff.2 hf) heq
  exact hab a' b' (fun h => hne (h ▸ rfl)) (by rw [heq']; exact hl)

-- A sublist of a concatenation, none of whose entries occurs in the second part, is a sublist of
-- the first part.
private theorem sublist_left {α : Type*} {l xs ys : List α} (h : l.Sublist (xs ++ ys))
    (hl : ∀ x ∈ l, x ∉ ys) : l.Sublist xs := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 h
  cases l₂ with
  | nil => simpa using h₁
  | cons x l₂ => exact absurd (h₂.subset (by simp)) (hl x (by simp))

-- A sublist of a concatenation, none of whose entries occurs in the first part, is a sublist of
-- the second part.
private theorem sublist_right {α : Type*} {l xs ys : List α} (h : l.Sublist (xs ++ ys))
    (hl : ∀ x ∈ l, x ∉ xs) : l.Sublist ys := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 h
  cases l₁ with
  | nil => simpa using h₂
  | cons x l₁ => exact absurd (h₁.subset (by simp)) (hl x (by simp))

-- A subsequence `a, b, a` of a concatenation has both symbols in one of the two parts.
private theorem mem_of_sublist_append {α : Type*} {a b : α} {xs ys : List α}
    (h : [a, b, a].Sublist (xs ++ ys)) : (a ∈ xs ∧ b ∈ xs) ∨ (a ∈ ys ∧ b ∈ ys) := by
  obtain ⟨r₁, r₂, h, h₁, h₂⟩ := List.sublist_append_iff.1 h
  rcases r₁ with _ | ⟨x, _ | ⟨y, _ | ⟨z, r₁⟩⟩⟩
  · subst h
    exact Or.inr ⟨h₂.subset (by simp), h₂.subset (by simp)⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨h₂.subset (by simp), h₂.subset (by simp)⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨h₁.subset (by simp), h₁.subset (by simp)⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    exact Or.inl ⟨h₁.subset (by simp), h₁.subset (by simp)⟩

-- The concatenation of two Davenport–Schinzel sequences with no common symbol is
-- Davenport–Schinzel.
private theorem isDavenportSchinzel_append {k s : ℕ} {xs ys : List (Fin k)}
    (hx : IsDavenportSchinzel s xs) (hy : IsDavenportSchinzel s ys) (hd : ∀ x ∈ xs, x ∉ ys) :
    IsDavenportSchinzel s (xs ++ ys) := by
  obtain ⟨hk, hs, hcx, habx⟩ := hx
  obtain ⟨-, -, hcy, haby⟩ := hy
  refine ⟨hk, hs, List.isChain_append.2 ⟨hcx, hcy, fun x hx y hy hxy => ?_⟩,
    fun a b hne hsub => ?_⟩
  · exact hd x (List.mem_of_mem_getLast? hx) (hxy ▸ List.mem_of_mem_head? hy)
  · rcases mem_of_sublist_append ((sublist_pattern a b hs).trans hsub) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine habx a b hne (sublist_left hsub fun x hx => ?_)
      rcases mem_pattern hx with rfl | rfl
      · exact hd x ha
      · exact hd x hb
    · refine haby a b hne (sublist_right hsub fun x hx hxs => ?_)
      rcases mem_pattern hx with rfl | rfl
      · exact hd x hxs ha
      · exact hd x hxs hb

/-! ### Order one -/

-- A list with distinct consecutive entries and a repeated entry `a` has a subsequence `a, b, a`
-- with `b ≠ a`.
private theorem exists_sublist_of_pair_sublist {α : Type*} {a : α} :
    ∀ {xs : List α}, xs.IsChain (· ≠ ·) → [a, a].Sublist xs → ∃ b, b ≠ a ∧ [a, b, a].Sublist xs
  | [], _, h => absurd h.length_le (by simp)
  | y :: rest, hc, h => by
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
    · obtain ⟨b, hb, hsub⟩ := exists_sublist_of_pair_sublist hc.tail h
      exact ⟨b, hb, hsub.cons y⟩
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      cases rest with
      | nil => exact absurd h.length_le (by simp)
      | cons z rest =>
        have hz := (List.isChain_cons_cons.1 hc).1
        have ha := List.mem_of_ne_of_mem hz (List.singleton_sublist.1 h)
        exact ⟨z, hz.symm, ((List.singleton_sublist.2 ha).cons_cons z).cons_cons _⟩

-- An order-one Davenport–Schinzel sequence has distinct entries.
private theorem nodup_of_isDavenportSchinzel_one {n : ℕ} {xs : List (Fin n)}
    (h : IsDavenportSchinzel 1 xs) : xs.Nodup := by
  rw [List.nodup_iff_sublist]
  intro a ha
  obtain ⟨b, hb, hsub⟩ := exists_sublist_of_pair_sublist h.2.2.1 ha
  exact h.2.2.2 a b hb.symm (by simpa using hsub)

-- The list of all symbols is an order-one Davenport–Schinzel sequence.
private theorem isDavenportSchinzel_finRange {n : ℕ} (hn : 1 ≤ n) :
    IsDavenportSchinzel 1 (List.finRange n) := by
  refine ⟨hn, le_rfl, (List.nodup_finRange n).isChain, fun a b _ hsub => ?_⟩
  have h := (List.nodup_finRange n).sublist (by simpa using hsub)
  simp at h

/-! ### Order two -/

-- A list containing `x` splits at the first occurrence of `x`.
private theorem exists_split_first {α : Type*} {x : α} :
    ∀ {l : List α}, x ∈ l → ∃ u v, l = u ++ x :: v ∧ x ∉ u
  | y :: l, h => by
    by_cases hy : y = x
    · exact ⟨[], l, by simp [hy], by simp⟩
    · obtain ⟨u, v, rfl, hu⟩ := exists_split_first (List.mem_of_ne_of_mem (Ne.symm hy) h)
      exact ⟨y :: u, v, rfl, by simp [Ne.symm hy, hu]⟩

-- A nonempty list with distinct consecutive entries and no subsequence `a, b, a, b` with `a ≠ b`
-- has an entry occurring exactly once.
private theorem exists_count_eq_one {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (xs : List α), xs.length ≤ k → xs ≠ [] → xs.IsChain (· ≠ ·) →
      (∀ a b, a ≠ b → ¬ [a, b, a, b].Sublist xs) → ∃ x ∈ xs, xs.count x = 1
  | 0, xs, hk, hne, _, _ => absurd (List.length_eq_zero_iff.1 (by omega)) hne
  | _, [], _, hne, _, _ => absurd rfl hne
  | k + 1, x :: rest, hk, _, hc, hab => by
    by_cases hx : x ∈ rest
    · obtain ⟨u, v, rfl, hxu⟩ := exists_split_first hx
      have hune : u ≠ [] := by
        rintro rfl
        exact (List.isChain_cons_cons.1 hc).1 rfl
      have hinf : u.IsInfix (x :: (u ++ x :: v)) := by
        simpa using List.infix_append [x] u (x :: v)
      have hyv : ∀ y ∈ u, y ∉ v := fun y hyu hyv =>
        hab x y (fun h => hxu (h ▸ hyu))
          (((List.singleton_sublist.2 hyu).append
            ((List.singleton_sublist.2 hyv).cons_cons x)).cons_cons x)
      obtain ⟨y, hyu, hcount⟩ := exists_count_eq_one k u
        (by simp only [List.length_cons, List.length_append] at hk; omega) hune
        (hc.infix hinf) fun a b hne h => hab a b hne (h.trans hinf.sublist)
      have hxy : x ≠ y := fun h => hxu (h ▸ hyu)
      refine ⟨y, by simp [hyu], ?_⟩
      simp [List.count_append, hxy, List.count_eq_zero.2 (hyv y hyu), hcount]
    · exact ⟨x, by simp, by simp [List.count_eq_zero.2 hx]⟩

-- Deleting an entry that occurs once, and one of its two neighbors when they are equal, keeps
-- distinct consecutive entries, removes exactly that symbol, and costs at most two entries.
private theorem exists_delete {α : Type*} [DecidableEq α] {xs : List α} {x : α}
    (hc : xs.IsChain (· ≠ ·)) (hx : x ∈ xs) (hcount : xs.count x = 1) :
    ∃ ys : List α, ys.Sublist xs ∧ ys.IsChain (· ≠ ·) ∧ ys.toFinset = xs.toFinset.erase x ∧
      xs.length ≤ ys.length + 2 := by
  obtain ⟨l, r, rfl, hxl⟩ := exists_split_first hx
  have hxr : x ∉ r := by
    have h : r.count x = 0 := by simpa [List.count_append, List.count_eq_zero.2 hxl] using hcount
    exact List.count_eq_zero.1 h
  have hcl : l.IsChain (· ≠ ·) := hc.infix (List.prefix_append l (x :: r)).isInfix
  have hcr : r.IsChain (· ≠ ·) :=
    hc.infix ((List.suffix_cons x r).trans (List.suffix_append l (x :: r))).isInfix
  have hfin : ∀ zs : List α, (∀ y, y ∈ zs ↔ y ≠ x ∧ (y ∈ l ∨ y ∈ r)) →
      zs.toFinset = (l ++ x :: r).toFinset.erase x := fun zs hzs => by
    ext y
    simp only [List.mem_toFinset, Finset.mem_erase, List.mem_append, List.mem_cons, hzs]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, h.imp_right Or.inr⟩
    · rintro ⟨hy, h | h | h⟩
      · exact ⟨hy, Or.inl h⟩
      · exact absurd h hy
      · exact ⟨hy, Or.inr h⟩
  have hmem : ∀ y, y ∈ l ++ r ↔ y ≠ x ∧ (y ∈ l ∨ y ∈ r) := fun y => by
    simp only [List.mem_append]
    constructor
    · rintro (h | h)
      · exact ⟨fun hy => hxl (hy ▸ h), Or.inl h⟩
      · exact ⟨fun hy => hxr (hy ▸ h), Or.inr h⟩
    · exact fun h => h.2
  -- The deletion merges the two neighbors of `x` when they are equal.
  by_cases hmerge : ∃ L p r', l = L ++ [p] ∧ r = p :: r'
  · obtain ⟨L, p, r', rfl, rfl⟩ := hmerge
    refine ⟨L ++ [p] ++ r', ?_, ?_, hfin _ fun y => ?_, ?_⟩
    · exact (List.Sublist.refl _).append
        ((List.sublist_cons_self p r').trans (List.sublist_cons_self x _))
    · refine List.isChain_append.2 ⟨hcl, hcr.tail, fun a ha b hb hab => ?_⟩
      have hp : (L ++ [p]).getLast? = some p := by simp
      rw [hp, Option.mem_def, Option.some.injEq] at ha
      subst ha
      obtain ⟨r'', rfl⟩ := List.head?_eq_some_iff.1 hb
      exact (List.isChain_cons_cons.1 hcr).1 hab
    · rw [← hmem]
      simp only [List.mem_append, List.mem_cons]
      tauto
    · simp only [List.length_append, List.length_cons]
      omega
  · refine ⟨l ++ r, ?_, ?_, hfin _ hmem, ?_⟩
    · exact (List.Sublist.refl l).append (List.sublist_cons_self x r)
    · refine List.isChain_append.2 ⟨hcl, hcr, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨L, rfl⟩ := List.getLast?_eq_some_iff.1 ha
      obtain ⟨r', rfl⟩ := List.head?_eq_some_iff.1 hb
      exact hmerge ⟨L, a, r', rfl, rfl⟩
    · simp only [List.length_append, List.length_cons]
      omega

-- A nonempty list with distinct consecutive entries and no subsequence `a, b, a, b` with `a ≠ b`
-- has at most `2k - 1` entries, for `k` distinct entries.
private theorem length_add_one_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (xs : List α), xs.toFinset.card ≤ k → xs ≠ [] → xs.IsChain (· ≠ ·) →
      (∀ a b, a ≠ b → ¬ [a, b, a, b].Sublist xs) → xs.length + 1 ≤ 2 * xs.toFinset.card
  | k, xs, hk, hne, hc, hab => by
    obtain ⟨x, hx, hcount⟩ := exists_count_eq_one xs.length xs le_rfl hne hc hab
    obtain ⟨ys, hsub, hcy, hfin, hlen⟩ := exists_delete hc hx hcount
    have hxf : x ∈ xs.toFinset := List.mem_toFinset.2 hx
    have hcard : ys.toFinset.card = xs.toFinset.card - 1 := by
      rw [hfin, Finset.card_erase_of_mem hxf]
    have hpos : 1 ≤ xs.toFinset.card := Finset.card_pos.2 ⟨x, hxf⟩
    by_cases hys : ys = []
    · subst hys
      have hall : ∀ y ∈ xs, x = y := fun y hy => by
        by_contra hxy
        have : y ∈ (([] : List α)).toFinset := by
          rw [hfin, Finset.mem_erase]
          exact ⟨Ne.symm hxy, List.mem_toFinset.2 hy⟩
        simp at this
      have hl : xs.length = 1 := by rw [← List.count_eq_length.2 hall, hcount]
      omega
    · cases k with
      | zero => omega
      | succ k =>
        have ih := length_add_one_le k ys (by omega) hys hcy
          fun a b hne h => hab a b hne (h.trans hsub)
        omega

-- `0, k, 0` patterns: the list `z, k₁, z, k₂, …, kₘ, z` has distinct consecutive entries when
-- no `kᵢ` is `z`.
private theorem isChain_zigzag {α : Type*} (z : α) :
    ∀ l : List α, (∀ k ∈ l, k ≠ z) → (z :: l.flatMap fun k => [k, z]).IsChain (· ≠ ·)
  | [], _ => List.isChain_singleton z
  | k :: l, hl => by
    have ih := isChain_zigzag z l fun k' hk' => hl k' (List.mem_cons_of_mem k hk')
    have hk : k ≠ z := hl k List.mem_cons_self
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact List.isChain_cons_cons.2 ⟨hk.symm, List.isChain_cons_cons.2 ⟨hk, ih⟩⟩

-- In the list `z, k₁, z, k₂, …, kₘ, z`, a symbol other than `z` occurs as often as in the `kᵢ`.
private theorem count_zigzag {α : Type*} [DecidableEq α] (z : α) {y : α} (hy : y ≠ z) :
    ∀ l : List α, (z :: l.flatMap fun k => [k, z]).count y = l.count y
  | [] => by simp [Ne.symm hy]
  | k :: l => by
    have ih := count_zigzag z hy l
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp [List.count_cons, Ne.symm hy] at ih ⊢
    omega

-- The list `z, k₁, z, k₂, …, kₘ, z` has `2m + 1` entries.
private theorem length_zigzag {α : Type*} (z : α) :
    ∀ l : List α, (z :: l.flatMap fun k => [k, z]).length = 2 * l.length + 1
  | [] => rfl
  | k :: l => by
    have ih := length_zigzag z l
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢
    omega

-- The list `0, 1, 0, 2, …, 0, m, 0` over `m + 1` symbols is an order-two Davenport–Schinzel
-- sequence of length `2m + 1`.
private theorem isDavenportSchinzel_zigzag (m : ℕ) :
    IsDavenportSchinzel 2 (0 :: ((List.finRange m).map Fin.succ).flatMap fun k => [k, 0]) ∧
      (0 :: ((List.finRange m).map Fin.succ).flatMap fun k => [k, (0 : Fin (m + 1))]).length =
        2 * m + 1 := by
  set l := (List.finRange m).map (Fin.succ : Fin m → Fin (m + 1)) with hl
  have hl0 : ∀ k ∈ l, k ≠ 0 := fun k hk => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk
    exact Fin.succ_ne_zero j
  have hnd : l.Nodup := (List.nodup_finRange m).map (Fin.succ_injective m)
  refine ⟨⟨by omega, by omega, isChain_zigzag 0 l hl0, fun a b hne hsub => ?_⟩, ?_⟩
  · have hsub' : [a, b, a, b].Sublist (0 :: l.flatMap fun k => [k, 0]) := by simpa using hsub
    have hca := hsub'.count_le a
    have hcb := hsub'.count_le b
    have h2a : [a, b, a, b].count a = 2 := by simp [Ne.symm hne]
    have h2b : [a, b, a, b].count b = 2 := by simp [hne]
    have hone : ∀ y : Fin (m + 1), y ≠ 0 →
        (0 :: l.flatMap fun k => [k, (0 : Fin (m + 1))]).count y ≤ 1 := fun y hy => by
      rw [count_zigzag 0 hy l]
      exact List.nodup_iff_count_le_one.1 hnd y
    by_cases ha : a = 0
    · subst ha
      have := hone b (Ne.symm hne)
      omega
    · have := hone a ha
      omega
  · rw [length_zigzag, hl, List.length_map, List.length_finRange]

/-! ### The statements -/

/-- **Superadditivity of Davenport–Schinzel lengths.** For an alphabet of $n \ge 1$ symbols and an
order $s \ge 1$, an order-$s$ Davenport–Schinzel sequence is a finite sequence of symbols in which
no two consecutive entries are equal and no two distinct symbols $a$ and $b$ alternate as
$a, b, a, b, \ldots$ along a subsequence of $s + 2$ entries; $\lambda_s(n)$ is the greatest length
of such a sequence. For all $m, n, s \ge 1$, $\lambda_s(m) + \lambda_s(n) \le \lambda_s(m + n)$.

Source: *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 12, as posted by
the course (the version read): Proposition 12.2 (p. 136), with the sequences and $\lambda_s(n)$ of
Definition 12.1 (p. 136); stated there for all $m$, $n$ and $s$. -/
theorem extremalLength_add_extremalLength_le {m n s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    extremalLength m s + extremalLength n s ≤ extremalLength (m + n) s := by
  obtain ⟨⟨xs, hxs, hxl⟩, -⟩ := isGreatest_extremalLength hm hs
  obtain ⟨⟨ys, hys, hyl⟩, -⟩ := isGreatest_extremalLength hn hs
  have hmn : 1 ≤ m + n := by omega
  have hx := isDavenportSchinzel_map (Fin.castAdd_injective m n) hmn hxs
  have hy := isDavenportSchinzel_map (Fin.natAdd_injective n m) hmn hys
  have happ := isDavenportSchinzel_append hx hy fun x hx hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hy
    have := congrArg Fin.val hb
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have h := (isGreatest_extremalLength hmn hs).2 ⟨_, happ, rfl⟩
  simpa [hxl, hyl] using h

/-- **Davenport–Schinzel lengths of order one and two.** For an alphabet of $n \ge 1$ symbols and
an order $s \ge 1$, an order-$s$ Davenport–Schinzel sequence is a finite sequence of symbols in
which no two consecutive entries are equal and no two distinct symbols $a$ and $b$ alternate as
$a, b, a, b, \ldots$ along a subsequence of $s + 2$ entries; $\lambda_s(n)$ is the greatest length
of such a sequence. For every $n \ge 1$, $\lambda_1(n) = n$ and $\lambda_2(n) = 2n - 1$.

Source: derived here, for the values $\lambda_1(n) = n$ and $\lambda_2(n) = 2n - 1$ of Lemma 12.5
(p. 137) of *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 12, as posted
by the course (the version read), with the sequences and $\lambda_s(n)$ of Definition 12.1
(p. 136); its proof calls the first value obvious and leaves the second as Exercise 12.6 (p. 139),
and both are stated there for every $n$. -/
theorem extremalLength_one_and_two {n : ℕ} (hn : 1 ≤ n) :
    extremalLength n 1 = n ∧ extremalLength n 2 = 2 * n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · obtain ⟨⟨xs, hxs, hxl⟩, hmax⟩ := isGreatest_extremalLength hn le_rfl
    refine le_antisymm ?_ ?_
    · rw [← hxl]
      simpa using (nodup_of_isDavenportSchinzel_one hxs).length_le_card
    · simpa using hmax ⟨_, isDavenportSchinzel_finRange hn, rfl⟩
  · obtain ⟨⟨xs, hxs, hxl⟩, hmax⟩ := isGreatest_extremalLength hn (by omega : 1 ≤ 2)
    refine le_antisymm ?_ ?_
    · rw [← hxl]
      by_cases hne : xs = []
      · simp [hne]
      · have hab : ∀ a b, a ≠ b → ¬ [a, b, a, b].Sublist xs := fun a b hab h =>
          hxs.2.2.2 a b hab (by simpa using h)
        have h := length_add_one_le _ xs le_rfl hne hxs.2.2.1 hab
        have hcard := Finset.card_le_univ xs.toFinset
        simp only [Fintype.card_fin] at hcard
        omega
    · obtain ⟨hz, hlen⟩ := isDavenportSchinzel_zigzag m
      have := hmax ⟨_, hz, rfl⟩
      simp only [hlen] at this
      omega

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
