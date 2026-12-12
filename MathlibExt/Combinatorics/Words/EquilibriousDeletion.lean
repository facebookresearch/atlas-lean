/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.EquilibriousWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
public import Mathlib.Data.Stream.Defs
import Mathlib.Data.Stream.Init

/-! # Cancellation of a finite binary prefix by paired deletion -/

namespace MetaMathlibExt

-- If the prefix already contains the letter, deletion does not reach into the stream.
private lemma deleteFirst_append (u : List Bool) (w : Stream' Bool) {b : Bool} (hb : b ∈ u) :
    deleteFirst (u ++ₛ w).get b = (u.erase b ++ₛ w).get := by
  obtain ⟨j, hj⟩ : ∃ j, u.idxOf? b = some j := by
    cases h : u.idxOf? b with
    | none => simp_all
    | some j => exact ⟨_, rfl⟩
  obtain ⟨hjlen, hget, hbefore⟩ := List.idxOf?_eq_some_iff.mp hj
  have hit : (u ++ₛ w).get j = b := (Stream'.get_append_left _ _ _ hjlen).trans hget
  have hpos : letterPosition (u ++ₛ w).get b 1 = j := by
    change Nat.nth (fun i ↦ (u ++ₛ w).get i = b) 0 = j
    rw [Nat.nth_zero_of_exists ⟨_, hit⟩, Nat.find_eq_iff]
    exact ⟨hit, fun i hi ↦ by
      change (u ++ₛ w).get i ≠ b
      rw [Stream'.get_append_left _ _ _ (hi.trans hjlen)]; exact hbefore _ hi⟩
  rw [List.erase_eq_eraseIdx, hj]; funext i
  rw [deleteFirst_apply, hpos]
  have he := List.length_eraseIdx_of_lt hjlen
  change (if i < j then (u ++ₛ w).get i else (u ++ₛ w).get (i + 1)) = (u.eraseIdx j ++ₛ w).get i
  by_cases hi : i < (u.eraseIdx j).length
  · rw [Stream'.get_append_left _ _ _ hi, List.getElem_eraseIdx hi]
    split_ifs with hij <;> exact Stream'.get_append_left _ _ _ (by omega)
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [ite_eq_right (by omega), hr, Stream'.get_append_right,
      show (u.eraseIdx j).length + r + 1 = u.length + r by omega, Stream'.get_append_right]

-- Remove one of each letter from a sufficiently long finite piece. The order of surviving
-- letters is inherited from List.erase, not fixed by their counts.
private lemma delete_prefix (k : ℕ) (u : List Bool) (h : ∀ b, k ≤ u.count b) :
    ∃ v : List Bool, (∀ b, v.count b + k = u.count b) ∧
      ∀ w : Stream' Bool, deletion^[k] (u ++ₛ w).get = (v ++ₛ w).get := by
  induction k generalizing u with
  | zero => exact ⟨u, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    let v := (u.erase false).erase true
    have n (b : Bool) : v.count b = u.count b - 1 := by cases b <;> simp [v]
    have hf : false ∈ u := List.count_pos_iff.mp (Nat.zero_lt_of_lt (h false))
    have ht : true ∈ u.erase false :=
      List.count_pos_iff.mp (by simpa using Nat.zero_lt_of_lt (h true))
    obtain ⟨z, hz, del⟩ := ih v (fun b ↦ by rw [n]; have := h b; omega)
    refine ⟨z, fun b ↦ ?_, fun w ↦ ?_⟩
    · have := hz b; rw [n] at this; have := h b; omega
    · rw [Function.iterate_succ_apply, deletion_eq_deleteFirst, deleteFirst_append _ _ hf,
        deleteFirst_append _ _ ht]; exact del w

private lemma counts_total (u : List Bool) : u.count true + u.count false = u.length := by
  simpa [List.count_eq_countP] using (List.length_eq_countP_add_countP (fun b ↦ b) (l := u)).symm

private lemma balanced_iff (u : List Bool) :
    IsEquilibriousWord (u.map fun x => if x then 0 else 1) ↔ u.count true = u.count false := by
  let c (b : Bool) : Fin 2 := if b then 0 else 1
  have hc : Function.Injective c := by decide
  change (u.map c).count (c true) = (u.map c).count (c false) ↔ _
  rw [List.count_map_of_injective _ _ hc, List.count_map_of_injective _ _ hc]

private lemma enough_prefix (w : Stream' Bool) (hw : BothLettersInfinite w) (k : ℕ) :
    ∃ n, ∀ b, k ≤ (w.take n).count b := by
  classical
  have count (n : ℕ) (b : Bool) : (w.take n).count b = Nat.count (fun i ↦ w.get i = b) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Stream'.take_succ', List.count_append, ih, Nat.count_succ]
      by_cases h : w.get n = b <;> simp [h]
  let m (b : Bool) := Nat.nth (fun i ↦ w.get i = b) k
  refine ⟨max (m true) (m false), fun b ↦ ?_⟩
  have hi : (Set.ofPred fun i ↦ w.get i = b).Infinite := bothLettersInfinite_iff.mp hw b
  rw [count, ← Nat.count_nth_of_infinite hi k]
  apply Nat.count_monotone (fun i ↦ w.get i = b)
  change m b ≤ max (m true) (m false)
  cases b <;> simp

/-- **Cancellation on a single infinite continuation.** Let a finite binary prefix have length
$2k$. For any fixed tail in which both letters occur infinitely often, deleting the first
remaining occurrence of each letter $k$ times restores that tail exactly when the prefix
contains equally many of the two letters.

Source: M. Coons, C. Ramsey and N. Strungaru, *Relative Position in Binary Substitutions*,
[Lemma 21, pp. 11–12](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=11),
characterize cancellation on every continuation. The fixed-tail converse is proved here. -/
public theorem deletion_iterate_prepend_eq_iff (u : List Bool) {k : ℕ} (hu : u.length = 2 * k)
    (w : Stream' Bool) (hw : BothLettersInfinite w) :
    deletion^[k] (u ++ₛ w).get = w.get ↔
      IsEquilibriousWord (u.map fun x => if x then 0 else 1) := by
  rw [balanced_iff]; constructor
  · intro heq
    -- Enlarge the prefix into the tail until all deletions take place in that finite block.
    obtain ⟨n, hn⟩ := enough_prefix w hw k
    let s := w.take n; let tail := w.drop n
    have hs : s ++ₛ tail = w := Stream'.append_take_drop n w
    obtain ⟨v, hv, hdel⟩ := delete_prefix k (u ++ s) (fun b ↦ by
      rw [List.count_append]; exact (hn b).trans (Nat.le_add_left ..))
    have same := hdel tail; rw [Stream'.append_append_stream, hs, heq, ← hs] at same
    have counts (b : Bool) := hv b
    simp only [List.count_append] at counts
    -- Exactly 2k letters disappeared: the surviving finite block has the original tail-prefix
    -- length. Equality of streams now says the *blocks* agree, hence so do their counts.
    have len : s.length = v.length := by
      have ha := counts true; have hb := counts false
      have := counts_total u; have := counts_total s; have := counts_total v; omega
    have e := Stream'.append_left_injective s v tail tail same len
    rw [← e] at counts; have ha := counts true; have hb := counts false; omega
  · intro heq
    have total := counts_total u
    obtain ⟨v, hv, hdel⟩ := delete_prefix k u (fun b ↦ by cases b <;> omega)
    have ha := hv true; have hb := hv false; have := counts_total v
    have empty : v = [] := List.length_eq_zero_iff.mp (by omega)
    simpa only [empty, Stream'.nil_append_stream] using hdel w

/-- **Prepending an equilibrious word is undone by deletion.** Let $u$ be a finite word in the
letters $a$ and $b$ of length $2k$. Then $u$ is equilibrious, that is, $a$ and $b$ occur equally
often in $u$, if and only if $D^k(uw) = w$ for every infinite binary word $w$ in which both
letters occur infinitely often, where $D$ deletes the first $b$ and the first $a$ of a word.

Here $a$ and $b$ play the roles of the letters $0$ and $1$ in the definition of equilibrious
words.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5,
[Lemma 21, pp. 11–12](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=11). -/
public theorem isEquilibriousWord_iff_deletion_iterate_prepend (u : List Bool) {k : ℕ}
    (hu : u.length = 2 * k) :
    IsEquilibriousWord (u.map fun x => if x then 0 else 1) ↔
      ∀ w, BothLettersInfinite w → deletion^[k] (u ++ₛ w) = w := by
  refine ⟨fun h w hw ↦ (deletion_iterate_prepend_eq_iff u hu w hw).mpr h, fun h ↦ ?_⟩
  let w : ℕ → Bool := fun i ↦ decide (i % 2 = 0)
  have hw : BothLettersInfinite w := by
    constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro i
    · refine ⟨2 * i + 2, ?_, by omega⟩; change decide _ = true; apply decide_eq_true; omega
    · refine ⟨2 * i + 3, ?_, by omega⟩; change decide _ = false; apply decide_eq_false; omega
  exact (deletion_iterate_prepend_eq_iff u hu w hw).mp (h w hw)

end MetaMathlibExt
