/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9162Merkle.Tree

/-!
# Levels: the bottom-up reading of the Merkle tree

Roots can be computed bottom-up: at each level adjacent nodes are paired and an
unpaired last node is carried up unchanged. This module defines
that reading (`up`, `upN`, `levelPath`) and proves that it is the RFC 9162
tree: `upN j l = [mth l]` once `2^j` covers the leaves (`upN_eq_mth`), and the
siblings met on the way up are exactly `PATH(m, D_n)` (`levelPath_eq_path`).
`Bridge.lean` identifies `up` with `Cslib.Crypto.MerkleTree.level`.
-/

namespace Rfc9162Merkle.Levels

open Rfc9162Merkle.Spec

section

variable {β : Type} (nodeH : β → β → β)

/-- One level up: pair adjacent nodes, carry an unpaired last node. -/
def up : List β → List β
  | a :: b :: rest => nodeH a b :: up rest
  | l => l

/-- `j` levels up. -/
def upN : Nat → List β → List β
  | 0, l => l
  | j + 1, l => upN j (up nodeH l)

/-- The sibling met at index `idx` on one level, if any. -/
def sib (idx : Nat) (l : List β) : List β :=
  if idx % 2 = 1 then (l[idx - 1]?).toList
  else if idx + 1 < l.length then (l[idx + 1]?).toList
  else []

/-- The siblings met going up `f` levels from index `idx`. -/
def levelPath : Nat → Nat → List β → List β
  | 0, _, _ => []
  | f + 1, idx, l => if l.length ≤ 1 then [] else sib idx l ++ levelPath f (idx / 2) (up nodeH l)

end

variable {β : Type} {nodeH : β → β → β}

theorem length_up : ∀ (l : List β), (up nodeH l).length = (l.length + 1) / 2
  | [] => by simp [up]
  | [_] => by simp [up]
  | a :: b :: rest => by
    simp only [up, List.length_cons, length_up rest]
    omega

theorem up_short : ∀ (l : List β), l.length ≤ 1 → up nodeH l = l
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

theorem upN_short (j : Nat) (l : List β) (h : l.length ≤ 1) : upN nodeH j l = l := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [upN, up_short l h, ih]

theorem upN_add (a b : Nat) (l : List β) : upN nodeH (a + b) l = upN nodeH a (upN nodeH b l) := by
  induction b generalizing l with
  | zero => rfl
  | succ b ih =>
    show upN nodeH (a + b) (up nodeH l) = upN nodeH a (upN nodeH b (up nodeH l))
    exact ih _

theorem up_append : ∀ (xs ys : List β), xs.length % 2 = 0 →
    up nodeH (xs ++ ys) = up nodeH xs ++ up nodeH ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, ys, h => by
    simp only [List.cons_append, up]
    rw [up_append rest ys (by simp at h; omega)]

/-- A paired position one level up. -/
theorem up_pair : ∀ (l : List β) (i : Nat) (h : 2 * i + 1 < l.length),
    (up nodeH l)[i]? = some (nodeH l[2 * i] l[2 * i + 1])
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, 0, _ => rfl
  | a :: b :: rest, i + 1, h => by
    simp only [up, List.getElem?_cons_succ]
    rw [up_pair rest i (by simp at h; omega)]
    simp only [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = (2 * i + 1) + 2 by omega,
      List.getElem_cons_succ]

/-- An unpaired last position, carried up. -/
theorem up_carry : ∀ (l : List β) (i : Nat), 2 * i + 1 = l.length → (up nodeH l)[i]? = l[2 * i]?
  | [], _, h => absurd h (Nat.succ_ne_zero _)
  | [_], i, h => by
    cases i with
    | zero => rfl
    | succ i => change 2 * (i + 1) + 1 = 1 at h; exfalso; omega
  | a :: b :: rest, i, h => by
    change 2 * i + 1 = rest.length + 2 at h
    cases i with
    | zero => exfalso; omega
    | succ i =>
      simp only [up, List.getElem?_cons_succ]
      rw [up_carry rest i (by omega)]
      simp only [show 2 * (i + 1) = 2 * i + 2 by omega, List.getElem?_cons_succ]

/-- `up` of an odd index: the node over the left sibling and this one. -/
theorem up_odd (l : List β) (idx : Nat) (h : idx < l.length) (ho : idx % 2 = 1) :
    (up nodeH l)[idx / 2]? = some (nodeH l[idx - 1] l[idx]) := by
  rw [up_pair l (idx / 2) (by omega)]
  congr 2 <;> congr 1 <;> omega

/-- `up` of an even index with a right sibling. -/
theorem up_even (l : List β) (idx : Nat) (h : idx + 1 < l.length) (he : idx % 2 = 0) :
    (up nodeH l)[idx / 2]? = some (nodeH l[idx] l[idx + 1]) := by
  rw [up_pair l (idx / 2) (by omega)]
  congr 2 <;> congr 1 <;> omega

/-- `up` of the last index when it is even: carried up. -/
theorem up_last (l : List β) (idx : Nat) (h : idx < l.length) (h' : ¬ idx + 1 < l.length)
    (he : idx % 2 = 0) : (up nodeH l)[idx / 2]? = l[idx]? := by
  rw [up_carry l (idx / 2) (by omega)]
  congr 1; omega

theorem length_upN (j : Nat) : ∀ (l : List β), l.length ≤ 2 ^ j → (upN nodeH j l).length ≤ 1 := by
  induction j with
  | zero => intro l h; simpa [upN] using h
  | succ j ih =>
    intro l h
    apply ih
    rw [length_up, Nat.pow_succ] at *
    omega

/-- `t` levels of `xs ++ ys` with `|xs| = 2^i`, `t ≤ i`, stay split. -/
theorem upN_append (t : Nat) : ∀ (i : Nat) (xs ys : List β), xs.length = 2 ^ i → t ≤ i →
    upN nodeH t (xs ++ ys) = upN nodeH t xs ++ upN nodeH t ys := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro i xs ys hx ht
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    show upN nodeH t (up nodeH (xs ++ ys)) = upN nodeH t (up nodeH xs) ++ upN nodeH t (up nodeH ys)
    rw [up_append xs ys (by rw [hx, Nat.pow_succ]; omega)]
    apply ih i'
    · rw [length_up, hx, Nat.pow_succ]; omega
    · omega

theorem lt_of_two_pow_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b :=
  Nat.lt_of_not_le fun hba => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hba))

theorem mth_split (l : List β) (emptyH : β) (h : 1 < l.length) :
    mth nodeH emptyH l = nodeH (mth nodeH emptyH (l.take (splitPoint l.length)))
      (mth nodeH emptyH (l.drop (splitPoint l.length))) := by
  rw [mth, dite_eq_left h]

theorem mth_single (a emptyH : β) : mth nodeH emptyH [a] = a := by
  rw [mth]; simp

/-- The bottom-up root is MTH: once `2^j` covers the leaves, `j` levels leave
exactly `[MTH]`. -/
theorem upN_eq_mth (emptyH : β) : ∀ (n : Nat) (j : Nat) (l : List β), l.length = n → 1 ≤ n →
    n ≤ 2 ^ j → upN nodeH j l = [mth nodeH emptyH l] := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j l hl h1 hj
    by_cases hn : n = 1
    · subst hn
      match l, hl with
      | [a], _ => rw [upN_short j [a] (by simp), mth_single]
    · have h2 : 1 < l.length := by omega
      have hk := splitPoint_lt l.length h2
      have hk2 := le_two_mul_splitPoint l.length h2
      let i := Nat.log2 (l.length - 1)
      have hki : splitPoint l.length = 2 ^ i := rfl
      -- i < j
      have hij : i < j := by
        have : 2 ^ i < 2 ^ j := by omega
        exact lt_of_two_pow_lt this
      let xs := l.take (splitPoint l.length)
      let ys := l.drop (splitPoint l.length)
      have hxs : xs.length = 2 ^ i := by
        simp only [xs, List.length_take]; omega
      have hys1 : 1 ≤ ys.length := by simp only [ys, List.length_drop]; omega
      have hys2 : ys.length ≤ 2 ^ i := by simp only [ys, List.length_drop]; omega
      have hl' : l = xs ++ ys := (List.take_append_drop _ _).symm
      have e1 : upN nodeH i xs = [mth nodeH emptyH xs] :=
        ih xs.length (by omega) i xs rfl (by omega) (by omega)
      have e2 : upN nodeH i ys = [mth nodeH emptyH ys] :=
        ih ys.length (by omega) i ys rfl hys1 hys2
      have hsplit : upN nodeH (i + 1) l = [mth nodeH emptyH l] := by
        rw [Nat.add_comm, upN_add, hl', upN_append i i xs ys hxs (Nat.le_refl _), e1, e2]
        show [nodeH _ _] = _
        rw [mth_split (xs ++ ys) emptyH (by rw [← hl']; exact h2), ← hl']
      have : j = (j - (i + 1)) + (i + 1) := by omega
      rw [this, upN_add, hsplit, upN_short _ _ (by simp)]

/-- `levelPath` over `a + b` levels splits at level `a`. -/
theorem levelPath_add (a : Nat) : ∀ (b idx : Nat) (l : List β),
    levelPath nodeH (a + b) idx l =
      levelPath nodeH a idx l ++ levelPath nodeH b (idx / 2 ^ a) (upN nodeH a l) := by
  induction a with
  | zero => intro b idx l; simp [levelPath, upN]
  | succ a ih =>
    intro b idx l
    rw [show a + 1 + b = (a + b) + 1 by omega]
    by_cases hl : l.length ≤ 1
    · have hb : levelPath nodeH b (idx / 2 ^ (a + 1)) (upN nodeH (a + 1) l) = [] := by
        rw [upN_short _ _ hl]
        cases b with
        | zero => rfl
        | succ b => simp [levelPath, hl]
      simp [levelPath, hl, hb]
    · simp only [levelPath, hl, ite_false, List.append_assoc]
      rw [ih b (idx / 2) (up nodeH l)]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      rfl

theorem levelPath_short (f idx : Nat) (l : List β) (h : l.length ≤ 1) : levelPath nodeH f idx l = [] := by
  cases f <;> simp [levelPath, h]

/-- Within the left power-of-two block, the path ignores the right part. -/
theorem levelPath_left (t : Nat) : ∀ (i idx : Nat) (xs ys : List β), xs.length = 2 ^ i →
    t ≤ i → idx < 2 ^ i →
    levelPath nodeH t idx (xs ++ ys) = levelPath nodeH t idx xs := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro i idx xs ys hx ht hidx
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hx2 : 2 ≤ xs.length := by rw [hx, Nat.pow_succ]; have := Nat.two_pow_pos i'; omega
    have h1 : ¬ (xs ++ ys).length ≤ 1 := by simp; omega
    have h2 : ¬ xs.length ≤ 1 := by omega
    simp only [levelPath, h1, h2, ite_false]
    congr 1
    · unfold sib
      by_cases ho : idx % 2 = 1
      · simp only [ho, ite_true]
        rw [List.getElem?_append_left (by omega)]
      · have hlt : idx + 1 < xs.length := by rw [hx, Nat.pow_succ] at *; omega
        have hlt' : idx + 1 < (xs ++ ys).length := by simp; omega
        simp only [ho, hlt, hlt', ite_true, ite_false]
        rw [List.getElem?_append_left hlt]
    · rw [up_append xs ys (by rw [hx, Nat.pow_succ]; omega)]
      apply ih i'
      · rw [length_up, hx, Nat.pow_succ]; omega
      · omega
      · rw [Nat.pow_succ] at hidx; omega

/-- In the right part, the path is the right part's own path. -/
theorem levelPath_right (t : Nat) : ∀ (i idx : Nat) (xs ys : List β), xs.length = 2 ^ i →
    t ≤ i → idx < ys.length → ys.length ≤ 2 ^ i →
    levelPath nodeH t (2 ^ i + idx) (xs ++ ys) = levelPath nodeH t idx ys := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro i idx xs ys hx ht hidx hys
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hp := Nat.two_pow_pos i'
    have hx2 : 2 ≤ xs.length := by rw [hx, Nat.pow_succ]; omega
    have h1 : ¬ (xs ++ ys).length ≤ 1 := by simp; omega
    have hrec : levelPath nodeH t ((2 ^ (i' + 1) + idx) / 2) (up nodeH (xs ++ ys)) =
        levelPath nodeH t (idx / 2) (up nodeH ys) := by
      rw [up_append xs ys (by rw [hx, Nat.pow_succ]; omega)]
      rw [show (2 ^ (i' + 1) + idx) / 2 = 2 ^ i' + idx / 2 by rw [Nat.pow_succ]; omega]
      apply ih i'
      · rw [length_up, hx, Nat.pow_succ]; omega
      · omega
      · rw [length_up]; omega
      · rw [length_up]; rw [Nat.pow_succ] at hys; omega
    by_cases hy : ys.length ≤ 1
    · -- ys is one leaf: idx = 0 and no sibling is added on the way up
      have hi0 : idx = 0 := by omega
      subst hi0
      rw [levelPath_short _ _ _ hy]
      simp only [levelPath, h1, ite_false]
      rw [hrec, up_short ys hy, levelPath_short _ _ _ hy]
      have hpar : ¬ ((2 ^ (i' + 1) + 0) % 2 = 1) := by rw [Nat.pow_succ]; omega
      have hlen : ¬ (2 ^ (i' + 1) + 0 + 1 < (xs ++ ys).length) := by
        simp only [List.length_append]; omega
      simp only [sib, hpar, hlen, ite_false, List.append_nil]
    · simp only [levelPath, h1, hy, ite_false]
      rw [hrec]
      congr 1
      unfold sib
      have hpar : (2 ^ (i' + 1) + idx) % 2 = idx % 2 := by rw [Nat.pow_succ]; omega
      rw [hpar]
      by_cases ho : idx % 2 = 1
      · simp only [ho, ite_true]
        rw [show 2 ^ (i' + 1) + idx - 1 = xs.length + (idx - 1) by omega,
          List.getElem?_append_right (by omega)]
        simp
      · have e : (2 ^ (i' + 1) + idx + 1 < (xs ++ ys).length) = (idx + 1 < ys.length) := by
          simp only [List.length_append]; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
        simp only [ho, ite_false, e]
        split
        · rw [show 2 ^ (i' + 1) + idx + 1 = xs.length + (idx + 1) by omega,
            List.getElem?_append_right (by omega)]
          simp
        · rfl

theorem levelPath_two_zero (g : Nat) (a b : β) : levelPath nodeH (g + 1) 0 [a, b] = [b] := by
  simp only [levelPath, List.length_cons, List.length_nil, sib]
  rw [levelPath_short _ _ _ (by simp [up])]
  simp

theorem levelPath_two_one (g : Nat) (a b : β) : levelPath nodeH (g + 1) 1 [a, b] = [a] := by
  simp only [levelPath, List.length_cons, List.length_nil, sib]
  rw [levelPath_short _ _ _ (by simp [up])]
  simp

/-- The siblings met going up are PATH(m, D_n) (§2.1.3.1). -/
theorem levelPath_eq_path (emptyH : β) : ∀ (n : Nat) (f idx : Nat) (l : List β), l.length = n →
    idx < n → n ≤ 2 ^ f → levelPath nodeH f idx l = path nodeH emptyH idx l := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f idx l hl hidx hf
    by_cases hn : n ≤ 1
    · rw [levelPath_short _ _ _ (by omega)]
      rw [path, dite_eq_right (by omega)]
    · have h2 : 1 < l.length := by omega
      have hk := splitPoint_lt l.length h2
      have hk2 := le_two_mul_splitPoint l.length h2
      let i := Nat.log2 (l.length - 1)
      have hki : splitPoint l.length = 2 ^ i := rfl
      have hif : i < f := by
        have : 2 ^ i < 2 ^ f := by omega
        exact lt_of_two_pow_lt this
      let xs := l.take (splitPoint l.length)
      let ys := l.drop (splitPoint l.length)
      have hxs : xs.length = 2 ^ i := by simp only [xs, List.length_take]; omega
      have hys1 : 1 ≤ ys.length := by simp only [ys, List.length_drop]; omega
      have hys2 : ys.length ≤ 2 ^ i := by simp only [ys, List.length_drop]; omega
      have hl' : l = xs ++ ys := (List.take_append_drop _ _).symm
      have ux : upN nodeH i xs = [mth nodeH emptyH xs] := upN_eq_mth emptyH _ i xs rfl (by omega) (by omega)
      have uy : upN nodeH i ys = [mth nodeH emptyH ys] := upN_eq_mth emptyH _ i ys rfl hys1 hys2
      have uxy : upN nodeH i l = [mth nodeH emptyH xs, mth nodeH emptyH ys] := by
        rw [hl', upN_append i i xs ys hxs (Nat.le_refl _), ux, uy]; rfl
      have hfs : f = i + (f - i) := by omega
      rw [path, dite_eq_left h2]
      simp only []
      rw [hfs, levelPath_add, uxy]
      obtain ⟨g, hg⟩ : ∃ g, f - i = g + 1 := ⟨f - i - 1, by omega⟩
      rw [hg]
      by_cases hm : idx < splitPoint l.length
      · rw [ite_eq_left hm]
        have hd : idx / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        rw [hd, levelPath_two_zero]
        congr 1
        have e : levelPath nodeH i idx l = levelPath nodeH i idx xs := by
          rw [hl']; exact levelPath_left i i idx xs ys hxs (Nat.le_refl _) (by omega)
        rw [e]
        exact ih xs.length (by omega) i idx xs rfl (by omega) (by omega)
      · rw [ite_eq_right hm]
        have hd : idx / 2 ^ i = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        rw [hd, levelPath_two_one]
        congr 1
        have e : levelPath nodeH i idx l = levelPath nodeH i (idx - splitPoint l.length) ys := by
          have e0 : idx = 2 ^ i + (idx - splitPoint l.length) := by omega
          conv => lhs; rw [hl', e0]
          exact levelPath_right i i (idx - splitPoint l.length) xs ys hxs (Nat.le_refl _)
            (by simp only [ys, List.length_drop]; omega) hys2
        rw [e]
        exact ih ys.length (by omega) i _ ys rfl (by simp only [ys, List.length_drop]; omega) hys2

end Rfc9162Merkle.Levels
