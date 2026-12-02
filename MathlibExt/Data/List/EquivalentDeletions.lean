/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
import Mathlib.GroupTheory.OrderOfElement

/-!
# Contiguity of equivalent deletions

Deleting a block of `ℓ` consecutive letters from a word `r` at different start positions can
leave the same word, as happens for deletions inside a repeat. This file proves that the start
positions of the deletions that leave a given word form an interval, along which the deleted
blocks rotate and `r` is periodic with period `ℓ`, and that insertions behave in the same way,
being deletions from the longer word. The words are reference sequences in the source, the
indel annotation study of Assmus, Kleffe, Schmitt and Brockmann, but nothing here depends on
the alphabet.

## Main results

* `List.contiguity_of_equivalent_deletions`: the deletions `r.take i ++ r.drop (i + ℓ)` and
  `r.take j ++ r.drop (j + ℓ)`, for `i ≤ j` and `j + ℓ ≤ r.length`, leave the same word exactly
  when `r[k] = r[k + ℓ]` for `i ≤ k < j`; with the neighbour, overlapping and distant cases of
  the source, the description of each class as an interval of start positions, the rotation of
  the deleted blocks, and the exchange of insertions and deletions.

## References

* J. Assmus, J. Kleffe, A. O. Schmitt and G. A. Brockmann, "Equivalent indels — ambiguous
  functional classes and redundancy in databases", PLoS ONE 8(5) (2013), e62803.
-/

namespace List

public section

variable {α : Type*}

/-- Entries of the word left by deleting the length-`ℓ` block at `i`. -/
private theorem getElem?_take_append_drop {r : List α} {ℓ i : ℕ} (hi : i ≤ r.length) (m : ℕ) :
    (r.take i ++ r.drop (i + ℓ))[m]? = if m < i then r[m]? else r[m + ℓ]? := by
  rw [getElem?_append, length_take_of_le hi]
  split_ifs with hm
  · rw [getElem?_take_of_lt hm]
  · rw [getElem?_drop]
    congr 1
    omega

/-- Two deletions of length `ℓ` at `i ≤ j` agree exactly when `r[k] = r[k + ℓ]` for `i ≤ k < j`. -/
private theorem take_append_drop_eq_iff {r : List α} {ℓ i j : ℕ} (hij : i ≤ j)
    (hj : j + ℓ ≤ r.length) :
    r.take i ++ r.drop (i + ℓ) = r.take j ++ r.drop (j + ℓ) ↔
      ∀ k (_ : i ≤ k) (_ : k < j), r[k] = r[k + ℓ] := by
  rw [List.ext_getElem?_iff]
  simp only [getElem?_take_append_drop (show i ≤ r.length by omega),
    getElem?_take_append_drop (show j ≤ r.length by omega)]
  constructor
  · intro h k hik hkj
    have hk := h k
    simp only [show ¬k < i by omega, hkj, ↓reduceIte,
      getElem?_eq_getElem (show k < r.length by omega),
      getElem?_eq_getElem (show k + ℓ < r.length by omega), Option.some_inj] at hk
    exact hk.symm
  · intro h m
    split_ifs with hmi hmj hmj
    · rfl
    · omega
    · rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega), h m (by omega) hmj]
    · rfl

/-- Membership in a rotation orbit is symmetric. -/
private theorem mem_tupleRotationOrbit_comm {n : ℕ} {x y : Fin n → α}
    (h : y ∈ MetaMathlibExt.tupleRotationOrbit x) : x ∈ MetaMathlibExt.tupleRotationOrbit y := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * (orderOf (finRotate n) - 1), ?_⟩
  have hpos : 0 < orderOf (finRotate n) := orderOf_pos _
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, ← pow_add, ← mul_one_add,
    show 1 + (orderOf (finRotate n) - 1) = orderOf (finRotate n) by omega, pow_mul',
    pow_orderOf_eq_one, one_pow, Equiv.Perm.coe_one, Function.comp_id]

/-- Shifting a deleted block one place to the right rotates it by one step when
`r[p] = r[p + ℓ]`. -/
private theorem block_succ {r : List α} {ℓ p : ℕ} (hp : p + 1 + ℓ ≤ r.length)
    (h : r[p] = r[p + ℓ]) :
    (fun t : Fin ℓ => r[p + 1 + t]) = (fun t : Fin ℓ => r[p + t]) ∘ ⇑(finRotate ℓ) := by
  funext t
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := t.2; omega⟩
  simp only [Function.comp_apply, coe_finRotate]
  split_ifs with ht
  · subst ht
    simp only [Fin.val_last, Nat.add_zero, show p + 1 + n = p + (n + 1) by omega]
    exact h.symm
  · simp only [show p + 1 + (t : ℕ) = p + (t + 1) by omega]

/-- Shifting a deleted block `m` places to the right rotates it by `m` steps when
`r[p] = r[p + ℓ]` for `i ≤ p < i + m`. -/
private theorem block_add {r : List α} {ℓ i : ℕ} : ∀ (m : ℕ) (hm : i + m + ℓ ≤ r.length)
    (_ : ∀ p (_ : i ≤ p) (_ : p < i + m), r[p] = r[p + ℓ]),
    (fun t : Fin ℓ => r[i + m + t]) = (fun t : Fin ℓ => r[i + t]) ∘ ⇑(finRotate ℓ ^ m)
  | 0, _, _ => by simp
  | m + 1, hm, h => by
    rw [pow_succ, Equiv.Perm.coe_mul, ← Function.comp_assoc,
      ← block_add m (by omega) fun p hp hp' => h p hp (by omega)]
    simp only [show i + (m + 1) = i + m + 1 by omega]
    exact block_succ (by omega) (h _ (by omega) (by omega))

/-- Inserting a word `s` of length `ℓ` after the first `j ≤ |r|` letters of `r` gives `a` exactly
when deleting the length-`ℓ` block of `a` at `j` gives `r` and that block is `s`. -/
private theorem take_append_append_drop_eq_iff {r s a : List α} {ℓ j : ℕ} (hj : j ≤ r.length)
    (hs : s.length = ℓ) :
    r.take j ++ s ++ r.drop j = a ↔
      j + ℓ ≤ a.length ∧ a.take j ++ a.drop (j + ℓ) = r ∧ (a.drop j).take ℓ = s := by
  subst hs
  constructor
  · rintro rfl
    have hA : (r.take j).length = j := length_take_of_le hj
    rw [append_assoc]
    refine ⟨by simp only [length_append]; omega, ?_, ?_⟩
    · rw [take_left' hA, ← drop_drop, drop_left' hA, drop_left' rfl, take_append_drop]
    · rw [drop_left' hA, take_left' rfl]
  · rintro ⟨hlen, rfl, h⟩
    have hA : (a.take j).length = j := length_take_of_le (by omega)
    have ha : a.take j ++ (a.drop j).take s.length ++ a.drop (j + s.length) = a := by
      rw [append_assoc, ← drop_drop, take_append_drop, take_append_drop]
    rw [h] at ha
    rw [take_left' hA, drop_left' hA, ha]

/-- **Contiguity of equivalent deletions.** Let `r` be a word of length `N` over a type `α`,
read as a reference sequence, and let `ℓ` be a natural number. Positions are counted from `0`:
for `j + ℓ ≤ N` the deletion `D_j` removes the length-`ℓ` block `r[j], …, r[j + ℓ - 1]` and
leaves the word `r.take j ++ r.drop (j + ℓ)` (the source counts from `1`, so this `D_j` is its
`D_{j+1}`). Two such deletions are equivalent when they leave the same word. Then:

1. (Neighbours.) For `j + 1 + ℓ ≤ N`, `D_j` and `D_{j+1}` are equivalent if and only if
   `r[j] = r[j + ℓ]`.
2. (Overlapping deletions.) If `i < j < i + ℓ`, `j + ℓ ≤ N` and `D_i` and `D_j` are equivalent,
   then every `D_k` with `i ≤ k ≤ j` is equivalent to `D_i` and to `D_j`.
3. (Distant deletions.) If `i + ℓ ≤ j`, `j + ℓ ≤ N` and `D_i` and `D_j` are equivalent, then
   every `D_k` with `i ≤ k ≤ j` is equivalent to `D_i` and to `D_j`.
4. For `i ≤ j` with `j + ℓ ≤ N`, `D_i` and `D_j` are equivalent if and only if
   `r[k] = r[k + ℓ]` for every `k` with `i ≤ k < j`, so the class of a deletion is found by
   extending from it in both directions while `r[k] = r[k + ℓ]` holds.
5. For `j + ℓ ≤ N` there are `a ≤ j ≤ b` with `b + ℓ ≤ N` such that a deletion `D_k`
   (`k + ℓ ≤ N`) is equivalent to `D_j` if and only if `a ≤ k ≤ b`, and `r[k] = r[k + ℓ]` for
   `a ≤ k < b`: each class is a contiguous run of start positions, and the stretch
   `r[a], …, r[b + ℓ - 1]` has period `ℓ`.
6. If `i + ℓ ≤ N`, `k + ℓ ≤ N` and `D_i` and `D_k` are equivalent, then the block deleted by
   `D_k`, as the `ℓ`-tuple `t ↦ r[k + t]`, lies in the rotation orbit
   (`MetaMathlibExt.tupleRotationOrbit`) of the block `t ↦ r[i + t]` deleted by `D_i`: the
   deleted alleles in one class are cyclic rotations of one another.
7. (Insertions.) For `j ≤ N`, a word `s` of length `ℓ` and a word `a`, inserting `s` into `r`
   after its first `j` letters, `r.take j ++ s ++ r.drop j`, gives `a` if and only if
   `j + ℓ ≤ |a|`, the deletion of the length-`ℓ` block of `a` at `j` leaves `r`, and that block,
   `(a.drop j).take ℓ`, is `s`. So, with the roles of the reference and the alternative sequence
   exchanged, the insertions of length `ℓ` into `r` that give `a` correspond, by their positions,
   to the deletions from `a` that leave `r`, which items 1 to 6 describe with `a` in place of `r`.

Source: J. Assmus, J. Kleffe, A. O. Schmitt and G. A. Brockmann, "Equivalent indels — ambiguous
functional classes and redundancy in databases", PLoS ONE 8(5) (2013), e62803, Methods &
Algorithms, section 2 (Theorems 1–3 and the summary after them) and section 3. -/
theorem contiguity_of_equivalent_deletions (r : List α) (ℓ : ℕ) :
    (∀ j (_ : j + 1 + ℓ ≤ r.length),
      r.take j ++ r.drop (j + ℓ) = r.take (j + 1) ++ r.drop (j + 1 + ℓ) ↔ r[j] = r[j + ℓ]) ∧
    (∀ i j, i < j → j < i + ℓ → j + ℓ ≤ r.length →
      r.take i ++ r.drop (i + ℓ) = r.take j ++ r.drop (j + ℓ) → ∀ k, i ≤ k → k ≤ j →
        r.take k ++ r.drop (k + ℓ) = r.take i ++ r.drop (i + ℓ) ∧
          r.take k ++ r.drop (k + ℓ) = r.take j ++ r.drop (j + ℓ)) ∧
    (∀ i j, i + ℓ ≤ j → j + ℓ ≤ r.length →
      r.take i ++ r.drop (i + ℓ) = r.take j ++ r.drop (j + ℓ) → ∀ k, i ≤ k → k ≤ j →
        r.take k ++ r.drop (k + ℓ) = r.take i ++ r.drop (i + ℓ) ∧
          r.take k ++ r.drop (k + ℓ) = r.take j ++ r.drop (j + ℓ)) ∧
    (∀ i j (_ : i ≤ j) (_ : j + ℓ ≤ r.length),
      r.take i ++ r.drop (i + ℓ) = r.take j ++ r.drop (j + ℓ) ↔
        ∀ k (_ : i ≤ k) (_ : k < j), r[k] = r[k + ℓ]) ∧
    (∀ j, j + ℓ ≤ r.length → ∃ (a b : ℕ) (_ : b + ℓ ≤ r.length), a ≤ j ∧ j ≤ b ∧
      (∀ k, k + ℓ ≤ r.length →
        (r.take k ++ r.drop (k + ℓ) = r.take j ++ r.drop (j + ℓ) ↔ a ≤ k ∧ k ≤ b)) ∧
      ∀ k (_ : a ≤ k) (_ : k < b), r[k] = r[k + ℓ]) ∧
    (∀ i k (_ : i + ℓ ≤ r.length) (_ : k + ℓ ≤ r.length),
      r.take i ++ r.drop (i + ℓ) = r.take k ++ r.drop (k + ℓ) →
        (fun t : Fin ℓ => r[k + t]) ∈
          MetaMathlibExt.tupleRotationOrbit fun t : Fin ℓ => r[i + t]) ∧
    ∀ j (s a : List α), j ≤ r.length → s.length = ℓ →
      (r.take j ++ s ++ r.drop j = a ↔
        j + ℓ ≤ a.length ∧ a.take j ++ a.drop (j + ℓ) = r ∧ (a.drop j).take ℓ = s) := by
  classical
  -- Deletions between two equivalent ones are equivalent to both.
  have between : ∀ i j, i ≤ j → j + ℓ ≤ r.length →
      r.take i ++ r.drop (i + ℓ) = r.take j ++ r.drop (j + ℓ) → ∀ k, i ≤ k → k ≤ j →
        r.take k ++ r.drop (k + ℓ) = r.take i ++ r.drop (i + ℓ) ∧
          r.take k ++ r.drop (k + ℓ) = r.take j ++ r.drop (j + ℓ) := by
    intro i j hij hj h k hik hkj
    have hP := (take_append_drop_eq_iff hij hj).1 h
    have hik' := (take_append_drop_eq_iff hik (by omega)).2
      fun p hip hpk => hP p hip (by omega)
    exact ⟨hik'.symm, hik'.symm.trans h⟩
  refine ⟨fun j hj => ?_, fun i j hij _ hj => between i j hij.le hj,
    fun i j hij hj => between i j (by omega) hj, fun i j hij hj => take_append_drop_eq_iff hij hj,
    fun j hj => ?_, fun i k hi hk h => ?_, fun j s a hj hs => take_append_append_drop_eq_iff hj hs⟩
  · rw [take_append_drop_eq_iff (Nat.le_succ j) hj]
    exact ⟨fun h => h j le_rfl (Nat.lt_succ_self j), fun h k hjk hkj => by
      obtain rfl : k = j := by omega
      exact h⟩
  · -- `a` is the least start `≤ j`, and `b` the greatest valid start `≥ j`, equivalent to `j`.
    have hlo : ∃ a, a ≤ j ∧ r.take a ++ r.drop (a + ℓ) = r.take j ++ r.drop (j + ℓ) :=
      ⟨j, le_rfl, rfl⟩
    let Q b := j ≤ b ∧ r.take b ++ r.drop (b + ℓ) = r.take j ++ r.drop (j + ℓ)
    obtain ⟨haj, hda⟩ := Nat.find_spec hlo
    have hjb : j ≤ Nat.findGreatest Q (r.length - ℓ) := Nat.le_findGreatest (by omega) ⟨le_rfl, rfl⟩
    have hb : Nat.findGreatest Q (r.length - ℓ) ≤ r.length - ℓ := Nat.findGreatest_le _
    obtain ⟨-, hdb⟩ : Q (Nat.findGreatest Q (r.length - ℓ)) :=
      Nat.findGreatest_spec (m := j) (by omega) ⟨le_rfl, rfl⟩
    have hPa := (take_append_drop_eq_iff haj hj).1 hda
    have hPb := (take_append_drop_eq_iff hjb (by omega)).1 hdb.symm
    refine ⟨Nat.find hlo, Nat.findGreatest Q (r.length - ℓ), by omega, haj, hjb,
      fun k hk => ⟨fun h => ?_, fun ⟨hak, hkb⟩ => ?_⟩, fun k hak hkb => ?_⟩
    · rcases le_total k j with hkj | hjk
      · exact ⟨Nat.find_min' hlo ⟨hkj, h⟩, hkj.trans hjb⟩
      · exact ⟨haj.trans hjk, Nat.le_findGreatest (by omega) ⟨hjk, h⟩⟩
    · rcases le_total k j with hkj | hjk
      · exact (take_append_drop_eq_iff hkj hj).2 fun p hkp hpj => hPa p (hak.trans hkp) hpj
      · exact ((take_append_drop_eq_iff hjk hk).2 fun p hjp hpk => hPb p hjp (by omega)).symm
    · rcases lt_or_ge k j with hkj | hjk
      · exact hPa k hak hkj
      · exact hPb k hjk hkb
  · rcases le_total i k with hik | hki
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
      exact ⟨m, block_add m hk ((take_append_drop_eq_iff hik hk).1 h)⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hki
      exact mem_tupleRotationOrbit_comm
        ⟨m, block_add m hi ((take_append_drop_eq_iff hki hi).1 h.symm)⟩

end

end List
