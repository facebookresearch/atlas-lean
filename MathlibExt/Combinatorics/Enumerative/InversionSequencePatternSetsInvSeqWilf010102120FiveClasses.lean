/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Triplewise
import Mathlib.Tactic.FinCases

/-!
# I-Wilf equivalences among five-pattern sets

We prove the four counting-function equalities for five-pattern sets containing `010`, `102`
and `120`. Split at the first global maximum: the prefix is nondecreasing and lies strictly
below every entry of the remaining block. The bijections act on that block, transferring
maximum repetitions to minimum repetitions, filling repeated maxima with the preceding lower
entry, or reversing the appropriate tail. They preserve length and positional inversion bounds.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24 (2024),
  Article A76, Theorem 9 (`integers-2024-A76-thm-9`).
-/

namespace MetaMathlibExt

namespace FiveClasses

private def patterns (asc : Bool) (mode : Fin 3) : Set (Fin 3 → ℕ) :=
  {![0, 1, 0], (![![1, 0, 0], ![1, 0, 1], ![1, 1, 0]] : Fin 3 → Fin 3 → ℕ) mode,
    ![1, 0, 2], ![1, 2, 0], if asc then ![2, 1, 0] else ![2, 0, 1]}

private def Allowed (asc : Bool) (mode : Fin 3) (x y z : ℕ) : Prop :=
  (x < y → x < z) ∧ (y < x → z ≤ x) ∧
    (y < x → z < x → if asc then y ≤ z else z ≤ y) ∧
    if mode = 0 then y < x → y ≠ z
    else if mode = 1 then x = z → x ≤ y else x = y → x ≤ z

private theorem allowed_iff_0 (asc : Bool) (x y z : ℕ) :
    Allowed asc 0 x y z ↔ ∀ p ∈ patterns asc 0, ¬ InvSeqPatternSameOrder x y z p := by
  cases asc <;> simp [Allowed, patterns, invSeqPatternSameOrder_iff] <;> omega

private theorem allowed_iff_1 (asc : Bool) (x y z : ℕ) :
    Allowed asc 1 x y z ↔ ∀ p ∈ patterns asc 1, ¬ InvSeqPatternSameOrder x y z p := by
  cases asc <;> simp [Allowed, patterns, invSeqPatternSameOrder_iff] <;> omega

private theorem allowed_iff_2 (asc : Bool) (x y z : ℕ) :
    Allowed asc 2 x y z ↔ ∀ p ∈ patterns asc 2, ¬ InvSeqPatternSameOrder x y z p := by
  cases asc <;> simp [Allowed, patterns, invSeqPatternSameOrder_iff] <;> omega

private theorem allowed_iff (asc : Bool) (mode : Fin 3) (x y z : ℕ) :
    Allowed asc mode x y z ↔ ∀ p ∈ patterns asc mode, ¬ InvSeqPatternSameOrder x y z p := by
  fin_cases mode
  · exact allowed_iff_0 asc x y z
  · exact allowed_iff_1 asc x y z
  · exact allowed_iff_2 asc x y z

open invSeq_wilf_000_010_100_120_101_110 (IsInversion)

private def Valid (asc : Bool) (mode : Fin 3) (a : ℕ) (r : List ℕ) : Prop :=
  (∀ x ∈ r, x ≤ a) ∧ (a :: r).Triplewise (Allowed asc mode)

/-- **Split at the first occurrence of a maximum.** If `a` occurs in the list `l` and bounds
every entry of `l`, then `l = p ++ a :: r` where every entry of `p` is strictly below `a` and
every entry of `r` is at most `a`. -/
public theorem first_max (a : ℕ) (l : List ℕ) (hm : a ∈ l) (hle : ∀ x ∈ l, x ≤ a) :
    ∃ p r, l = p ++ a :: r ∧ (∀ x ∈ p, x < a) ∧ ∀ x ∈ r, x ≤ a := by
  induction l with
  | nil => simp at hm
  | cons x l ih =>
    by_cases hx : x = a
    · subst x
      exact ⟨[], l, rfl, by simp, fun y hy => hle y (by simp [hy])⟩
    · obtain ⟨p, r, hr, hp, hrl⟩ := ih (by simpa [Ne.symm hx] using hm)
        (fun y hy => hle y (by simp [hy]))
      exact ⟨x :: p, r, by simp [hr], by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨lt_of_le_of_ne (hle x (by simp)) hx, hp⟩, hrl⟩

private theorem decompose (asc : Bool) (mode : Fin 3) (l : List ℕ)
    (ht : l.Triplewise (Allowed asc mode)) (hl : 0 < l.length) :
    ∃ p a r, l = p ++ a :: r ∧ (∀ x ∈ p, x < a) ∧ Valid asc mode a r ∧
      p.Pairwise (· ≤ ·) ∧ ∀ x ∈ p, ∀ y ∈ r, x < y := by
  let a := l.maximum_of_length_pos hl
  obtain ⟨p, r, heq, hp, hr⟩ := first_max a l (List.maximum_of_length_pos_mem hl)
    (fun x hx => List.le_maximum_of_mem hx (List.coe_maximum_of_length_pos hl).symm)
  have ht' : (p ++ a :: r).Triplewise (Allowed asc mode) := heq ▸ ht
  obtain ⟨_, htail, hcross, hpairs⟩ := List.triplewise_append.mp ht'
  refine ⟨p, a, r, heq, hp, ⟨hr, htail⟩, ?_, ?_⟩
  · apply (hpairs a (by simp)).imp_of_mem
    intro x y hx hy h
    have hx' := hp x hx
    have hy' := hp y hy
    have h' := h.2.1
    omega
  · intro x hx y hy
    exact (List.pairwise_cons.mp (hcross x hx)).1 y hy |>.1 (hp x hx)

private theorem join (asc : Bool) (mode : Fin 3) (p : List ℕ) (a : ℕ) (r : List ℕ)
    (hp : p.Pairwise (· ≤ ·)) (hpa : ∀ x ∈ p, x < a)
    (hpr : ∀ x ∈ p, ∀ y ∈ r, x < y) (hr : Valid asc mode a r) :
    (p ++ a :: r).Triplewise (Allowed asc mode) := by
  refine List.triplewise_append.mpr ⟨?_, hr.2, ?_, ?_⟩
  · rw [List.triplewise_iff_getElem]
    intro i j k hij hjk hk
    have h := List.pairwise_iff_getElem.mp hp
    have h₁ := h i j (by omega) (by omega) hij
    have h₂ := h j k (by omega) hk hjk
    fin_cases mode <;> cases asc <;> simp [Allowed] <;> omega
  · intro x hx
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    have hy' : x < y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpa x hx
      · exact hpr x hx y hy
    have hz' : x < z := by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hpa x hx
      · exact hpr x hx z hz
    fin_cases mode <;> cases asc <;> simp [Allowed] <;> omega
  · intro z hz
    apply hp.imp_of_mem
    intro x y hx hy hxy
    have hz' : y < z := by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hpa y hy
      · exact hpr y hy z hz
    fin_cases mode <;> cases asc <;> simp [Allowed] <;> omega

/-- **Inversion bounds of a split list.** If `p ++ a :: r` satisfies the positional inversion
bound (`IsInversion`), then so does `p`, and `a` is at most the length of `p`. -/
public theorem bound_parts (p : List ℕ) (a : ℕ) (r : List ℕ)
    (hb : IsInversion (p ++ a :: r)) : IsInversion p ∧ a ≤ p.length := by
  constructor
  · intro i hi
    have h := hb i (by simp; omega)
    rw [List.getElem_append_left hi] at h
    exact h
  · simpa using hb p.length (by simp)

/-- **Joining inversion-bounded pieces.** If `p` satisfies the positional inversion bound
(`IsInversion`), `a` is at most the length of `p`, and every entry of `r` is at most `a`, then
`p ++ a :: r` satisfies the positional inversion bound. -/
public theorem bound_join (p : List ℕ) (a : ℕ) (r : List ℕ) (hp : IsInversion p)
    (ha : a ≤ p.length) (hr : ∀ x ∈ r, x ≤ a) : IsInversion (p ++ a :: r) := by
  intro i hi
  by_cases hip : i < p.length
  · simpa [List.getElem_append_left hip] using hp i hip
  · rw [List.getElem_append_right (by omega)]
    have hir : i - p.length < (a :: r).length := by simp at hi ⊢; omega
    have hle : (a :: r)[i - p.length] ≤ a := by
      have hall : ∀ x ∈ a :: r, x ≤ a := List.forall_mem_cons.mpr ⟨le_rfl, hr⟩
      exact hall _ (List.getElem_mem hir)
    omega

/-- **Rewrite the tail after the first maximum.** For a nonempty list with maximum `a`, keep the
longest prefix of entries strictly below `a` and the first copy of `a`, and replace the rest of
the list (after that copy) by `f a` applied to it. The empty list is sent to the empty list. -/
@[expose] public noncomputable def changeTail (f : ℕ → List ℕ → List ℕ) (l : List ℕ) : List ℕ :=
  if h : 0 < l.length then
    let a := l.maximum_of_length_pos h
    l.takeWhile (· < a) ++ a :: f a (l.dropWhile (· < a)).tail
  else []

/-- **`changeTail` on a split list.** If every entry of `p` is strictly below `a` and every
entry of `r` is at most `a`, then `changeTail f (p ++ a :: r) = p ++ a :: f a r`. -/
public theorem changeTail_join (f : ℕ → List ℕ → List ℕ) (p : List ℕ) (a : ℕ)
    (r : List ℕ) (hp : ∀ x ∈ p, x < a) (hr : ∀ x ∈ r, x ≤ a) :
    changeTail f (p ++ a :: r) = p ++ a :: f a r := by
  have hl : 0 < (p ++ a :: r).length := by simp
  have hm : (p ++ a :: r).maximum_of_length_pos hl = a := by
    apply WithBot.coe_injective
    rw [List.coe_maximum_of_length_pos, List.maximum_eq_coe_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hp x hx).le
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact hr x hx
  simp only [changeTail, dite_eq_left hl, hm]
  rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hp x hx)),
    List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hp x hx))]
  simp

private abbrev Words (asc : Bool) (mode : Fin 3) (n : ℕ) :=
  {l : List ℕ // l.Triplewise (Allowed asc mode) ∧ IsInversion l ∧ l.length = n}

private theorem indexed_iff (asc : Bool) (mode : Fin 3) {n : ℕ} (e : Fin n → ℕ) :
    (∀ p ∈ patterns asc mode, ¬ InvSeqContainsPattern e p) ↔
      (List.ofFn e).Triplewise (Allowed asc mode) := by
  rw [List.triplewise_iff_getElem]
  constructor
  · intro h i j k hij hjk hk
    have hk' : k < n := by simpa using hk
    simpa using (allowed_iff asc mode (e ⟨i, by omega⟩) (e ⟨j, by omega⟩)
      (e ⟨k, hk'⟩)).mpr (fun p hp hs => h p hp
        ((invSeqContainsPattern_iff_exists_indices e p).mpr
          ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk'⟩, hij, hjk, hs⟩))
  · intro h p hp hc
    obtain ⟨i, j, k, hij, hjk, hs⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hc
    have ht : Allowed asc mode (e i) (e j) (e k) := by
      simpa using h i.val j.val k.val hij hjk (by simp)
    exact (allowed_iff ..).mp ht p hp hs

private noncomputable def indexedEquiv (asc : Bool) (mode : Fin 3) (n : ℕ) :
    {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns asc mode,
      ¬ InvSeqContainsPattern e p} ≃ Words asc mode n := by
  have bound (e : Fin n → ℕ) : IsInversion (List.ofFn e) ↔ ∀ i, e i ≤ i := by
    simp [IsInversion, Fin.forall_iff]
  refine Equiv.ofBijective (fun e => ⟨List.ofFn e.1, (indexed_iff asc mode e.1).mp e.2.2,
    (bound e.1).mpr e.2.1, List.length_ofFn⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, ht, hb, rfl⟩
    refine ⟨⟨l.get, (bound l.get).mp ?_, (indexed_iff asc mode l.get).mpr ?_⟩,
      Subtype.ext (List.ofFn_get l)⟩
    · simpa using hb
    · simpa using ht

private structure TailMap (f : ℕ → List ℕ → List ℕ) (asc : Bool) (mode : Fin 3)
    (asc' : Bool) (mode' : Fin 3) : Prop where
  valid : ∀ a r, Valid asc mode a r → Valid asc' mode' a (f a r)
  length : ∀ a r, Valid asc mode a r → (f a r).length = r.length
  mem : ∀ a r, Valid asc mode a r → ∀ x ∈ f a r, x = a ∨ x ∈ r

private theorem changeTail_data (f : ℕ → List ℕ → List ℕ) (asc : Bool) (mode : Fin 3)
    (asc' : Bool) (mode' : Fin 3) (hf : TailMap f asc mode asc' mode')
    (l : List ℕ) (ht : l.Triplewise (Allowed asc mode)) (hb : IsInversion l) :
    (changeTail f l).Triplewise (Allowed asc' mode') ∧ IsInversion (changeTail f l) ∧
      (changeTail f l).length = l.length := by
  by_cases hl : 0 < l.length
  · obtain ⟨p, a, r, heq, hp, hr, hsort, hsep⟩ := decompose asc mode l ht hl
    have hb' : IsInversion (p ++ a :: r) := heq ▸ hb
    rw [heq, changeTail_join f p a r hp hr.1]
    have hout := hf.valid a r hr
    have hsep' : ∀ x ∈ p, ∀ y ∈ f a r, x < y := by
      intro x hx y hy
      rcases hf.mem a r hr y hy with rfl | hy
      · exact hp x hx
      · exact hsep x hx y hy
    exact ⟨join asc' mode' p a (f a r) hsort hp hsep' hout,
      bound_join p a (f a r) (bound_parts p a r hb').1 (bound_parts p a r hb').2 hout.1,
      by simp [hf.length a r hr]⟩
  · have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [changeTail, IsInversion]

private theorem changeTail_inverse (f g : ℕ → List ℕ → List ℕ) (asc : Bool)
    (mode : Fin 3) (asc' : Bool) (mode' : Fin 3) (hf : TailMap f asc mode asc' mode')
    (hinv : ∀ a r, Valid asc mode a r → g a (f a r) = r)
    (l : List ℕ) (ht : l.Triplewise (Allowed asc mode)) :
    changeTail g (changeTail f l) = l := by
  by_cases hl : 0 < l.length
  · obtain ⟨p, a, r, heq, hp, hr, _, _⟩ := decompose asc mode l ht hl
    rw [heq, changeTail_join f p a r hp hr.1,
      changeTail_join g p a (f a r) hp (hf.valid a r hr).1, hinv a r hr]
  · have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [changeTail]

private noncomputable def wordEquiv (f g : ℕ → List ℕ → List ℕ) (asc : Bool)
    (mode : Fin 3) (asc' : Bool) (mode' : Fin 3)
    (hf : TailMap f asc mode asc' mode') (hg : TailMap g asc' mode' asc mode)
    (hgf : ∀ a r, Valid asc mode a r → g a (f a r) = r)
    (hfg : ∀ a r, Valid asc' mode' a r → f a (g a r) = r) (n : ℕ) :
    Words asc mode n ≃ Words asc' mode' n where
  toFun l := let h := changeTail_data f asc mode asc' mode' hf l.1 l.2.1 l.2.2.1
    ⟨changeTail f l.1, h.1, h.2.1, h.2.2.trans l.2.2.2⟩
  invFun l := let h := changeTail_data g asc' mode' asc mode hg l.1 l.2.1 l.2.2.1
    ⟨changeTail g l.1, h.1, h.2.1, h.2.2.trans l.2.2.2⟩
  left_inv l := Subtype.ext (changeTail_inverse f g asc mode asc' mode' hf hgf l.1 l.2.1)
  right_inv l := Subtype.ext (changeTail_inverse g f asc' mode' asc mode hg hfg l.1 l.2.1)

private theorem count_eq (f g : ℕ → List ℕ → List ℕ) (asc : Bool) (mode : Fin 3)
    (asc' : Bool) (mode' : Fin 3) (hf : TailMap f asc mode asc' mode')
    (hg : TailMap g asc' mode' asc mode)
    (hgf : ∀ a r, Valid asc mode a r → g a (f a r) = r)
    (hfg : ∀ a r, Valid asc' mode' a r → f a (g a r) = r) :
    invSeqAvoidCount (patterns asc mode) = invSeqAvoidCount (patterns asc' mode') := by
  funext n
  exact Nat.card_congr ((indexedEquiv asc mode n).trans
    ((wordEquiv f g asc mode asc' mode' hf hg hgf hfg n).trans
      (indexedEquiv asc' mode' n).symm))

private def LowOrder (asc : Bool) (x y : ℕ) : Prop := if asc then x ≤ y else y ≤ x

private theorem valid_101 (asc : Bool) (a : ℕ) (r : List ℕ) :
    Valid asc 1 a r ↔ (∀ x ∈ r, x ≤ a) ∧
      r.Pairwise (fun x y => (y = a → x = a) ∧ (x < a → y < a → LowOrder asc x y)) := by
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨hb, (List.triplewise_cons.mp ht).1.imp_of_mem ?_⟩
    intro x y hx hy h
    have hx' := hb x hx
    have hy' := hb y hy
    cases asc <;> simp [Allowed, LowOrder] at h ⊢ <;> omega
  · rintro ⟨hb, hp⟩
    refine ⟨hb, List.Triplewise.cons (hp.imp_of_mem ?_) ?_⟩
    · intro x y hx hy h
      have hx' := hb x hx
      have hy' := hb y hy
      cases asc <;> simp [Allowed, LowOrder] at h ⊢ <;> omega
    · rw [List.triplewise_iff_getElem]
      intro i j k hij hjk hk
      have hi : i < r.length := by omega
      have hj : j < r.length := by omega
      have hx := hb _ (List.getElem_mem hi)
      have hy := hb _ (List.getElem_mem hj)
      have hz := hb _ (List.getElem_mem hk)
      have h := List.pairwise_iff_getElem.mp hp
      have h₁ := h i j hi hj hij
      have h₂ := h j k hj hk hjk
      have h₃ := h i k hi hk (hij.trans hjk)
      cases asc <;> simp [Allowed, LowOrder] at h₁ h₂ h₃ ⊢ <;> omega

private theorem valid_110 (a : ℕ) (r : List ℕ) :
    Valid true 2 a r ↔ (∀ x ∈ r, x ≤ a) ∧
      r.Pairwise (fun x y => (x = a → y = a) ∧ (x < a → y < a → x ≤ y)) := by
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨hb, (List.triplewise_cons.mp ht).1.imp_of_mem ?_⟩
    intro x y hx hy h
    have hx' := hb x hx
    have hy' := hb y hy
    simp [Allowed] at h ⊢
    omega
  · rintro ⟨hb, hp⟩
    refine ⟨hb, List.Triplewise.cons (hp.imp_of_mem ?_) ?_⟩
    · intro x y hx hy h
      have hx' := hb x hx
      have hy' := hb y hy
      simp [Allowed] at h ⊢
      omega
    · rw [List.triplewise_iff_getElem]
      intro i j k hij hjk hk
      have hi : i < r.length := by omega
      have hj : j < r.length := by omega
      have hx := hb _ (List.getElem_mem hi)
      have hy := hb _ (List.getElem_mem hj)
      have hz := hb _ (List.getElem_mem hk)
      have h := List.pairwise_iff_getElem.mp hp
      have h₁ := h i j hi hj hij
      have h₂ := h j k hj hk hjk
      have h₃ := h i k hi hk (hij.trans hjk)
      simp [Allowed] at h₁ h₂ h₃ ⊢
      omega

private theorem reverse_valid (a : ℕ) (r : List ℕ) (h : Valid false 1 a r) :
    Valid true 2 a r.reverse := by
  obtain ⟨hb, hp⟩ := (valid_101 false a r).mp h
  apply (valid_110 a r.reverse).mpr
  refine ⟨fun x hx => hb x (List.mem_reverse.mp hx), ?_⟩
  rw [List.pairwise_reverse]
  exact hp.imp (fun {x y} h => ⟨h.1, fun hy hx => h.2 hx hy⟩)

private theorem reverse_valid' (a : ℕ) (r : List ℕ) (h : Valid true 2 a r) :
    Valid false 1 a r.reverse := by
  obtain ⟨hb, hp⟩ := (valid_110 a r).mp h
  apply (valid_101 false a r.reverse).mpr
  refine ⟨fun x hx => hb x (List.mem_reverse.mp hx), ?_⟩
  rw [List.pairwise_reverse]
  exact hp.imp (fun {x y} h => ⟨h.1, fun hy hx => h.2 hx hy⟩)

private theorem reverse_map : TailMap (fun _ r => r.reverse) false 1 true 2 :=
  ⟨reverse_valid, fun _ _ _ => List.length_reverse, fun _ _ _ _ hx =>
    Or.inr (List.mem_reverse.mp hx)⟩

private theorem reverse_map' : TailMap (fun _ r => r.reverse) true 2 false 1 :=
  ⟨reverse_valid', fun _ _ _ => List.length_reverse, fun _ _ _ _ hx =>
    Or.inr (List.mem_reverse.mp hx)⟩

private theorem split_equal (a : ℕ) (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a)
    (hp : r.Pairwise (fun x y => y = a → x = a)) :
    ∃ u v, r = u ++ v ∧ (∀ x ∈ u, x = a) ∧ ∀ x ∈ v, x < a := by
  induction r with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x r ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp hp
    by_cases hxa : x = a
    · obtain ⟨u, v, heq, hu, hv⟩ := ih (fun y hy => hb y (by simp [hy])) hr
      exact ⟨x :: u, v, by simp [heq], by simpa using And.intro hxa hu, hv⟩
    · refine ⟨[], x :: r, rfl, by simp, ?_⟩
      intro y hy
      have hya : y ≠ a := by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxa
        · exact fun h => hxa (hx y hy h)
      exact lt_of_le_of_ne (hb y hy) hya

private def turn (a : ℕ) (r : List ℕ) : List ℕ :=
  r.takeWhile (· = a) ++ (r.dropWhile (· = a)).reverse

private theorem turn_split (a : ℕ) (u v : List ℕ) (hu : ∀ x ∈ u, x = a)
    (hv : ∀ x ∈ v, x < a) : turn a (u ++ v) = u ++ v.reverse := by
  have hc : v.takeWhile (· = a) = [] ∧ v.dropWhile (· = a) = v := by
    cases v with
    | nil => simp
    | cons x v => simp [(hv x (by simp)).ne]
  rw [turn, List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hu x hx)),
    List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hu x hx)), hc.1, hc.2]
  simp

private theorem turn_perm (a : ℕ) (r : List ℕ) : (turn a r).Perm r := by
  have h := (List.Perm.refl (r.takeWhile (· = a))).append
    (List.reverse_perm (r.dropWhile (· = a)))
  simpa [turn] using h

private theorem turn_valid (asc : Bool) (a : ℕ) (r : List ℕ) (h : Valid asc 1 a r) :
    Valid (!asc) 1 a (turn a r) := by
  obtain ⟨hb, hp⟩ := (valid_101 asc a r).mp h
  obtain ⟨u, v, heq, hu, hv⟩ := split_equal a r hb (hp.imp fun h => h.1)
  have hp' : (u ++ v).Pairwise (fun x y => (y = a → x = a) ∧
      (x < a → y < a → LowOrder asc x y)) := heq ▸ hp
  have hvp : v.Pairwise (LowOrder asc) := (List.pairwise_append.mp hp').2.1.imp_of_mem
    (fun {x y} hx hy h => h.2 (hv x hx) (hv y hy))
  have hvp' : v.reverse.Pairwise (LowOrder (!asc)) := by
    rw [List.pairwise_reverse]
    exact hvp.imp (fun {x y} h => by cases asc <;> simpa [LowOrder] using h)
  apply (valid_101 (!asc) a (turn a r)).mpr
  refine ⟨fun x hx => hb x ((turn_perm a r).mem_iff.mp hx), ?_⟩
  rw [heq, turn_split a u v hu hv]
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    have hx' := hu x hx
    have hy' := hu y hy
    subst x y
    simp
  · apply hvp'.imp_of_mem
    intro x y hx hy h
    have hx' := hv x (List.mem_reverse.mp hx)
    have hy' := hv y (List.mem_reverse.mp hy)
    exact ⟨fun he => (hy'.ne he).elim, fun _ _ => h⟩
  · intro x hx y hy
    have hx' := hu x hx
    have hy' := hv y (List.mem_reverse.mp hy)
    subst x
    simp [hy'.ne]

private theorem turn_inverse (asc : Bool) (a : ℕ) (r : List ℕ) (h : Valid asc 1 a r) :
    turn a (turn a r) = r := by
  obtain ⟨hb, hp⟩ := (valid_101 asc a r).mp h
  obtain ⟨u, v, heq, hu, hv⟩ := split_equal a r hb (hp.imp fun h => h.1)
  rw [heq, turn_split a u v hu hv,
    turn_split a u v.reverse hu (fun x hx => hv x (List.mem_reverse.mp hx)),
    List.reverse_reverse]

private theorem turn_map (asc : Bool) : TailMap turn asc 1 (!asc) 1 :=
  ⟨turn_valid asc, fun a r _ => (turn_perm a r).length_eq,
    fun a r _ _ hx => Or.inr ((turn_perm a r).mem_iff.mp hx)⟩

private def Sparse (c : ℕ) (r : List ℕ) : Prop :=
  (∀ x ∈ r, x = 0 ∨ c < x) ∧ r.Pairwise (fun x y => x = 0 ∨ y = 0 ∨ x < y)

private def Dense (c : ℕ) (r : List ℕ) : Prop :=
  (∀ x ∈ r, c ≤ x) ∧ r.Pairwise (· ≤ ·)

private def stretch (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: r => if x = 0 then c :: stretch c r else x :: stretch x r

private def compress (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: r => (if x = c then 0 else x) :: compress x r

private theorem stretch_length (c : ℕ) (r : List ℕ) : (stretch c r).length = r.length := by
  induction r generalizing c with
  | nil => rfl
  | cons x r ih => by_cases hx : x = 0 <;> simp [stretch, hx, ih]

private theorem compress_length (c : ℕ) (r : List ℕ) : (compress c r).length = r.length := by
  induction r generalizing c with
  | nil => rfl
  | cons x r ih => simp [compress, ih]

private theorem stretch_spec (c : ℕ) (r : List ℕ) (h : Sparse c r) :
    Dense c (stretch c r) ∧ compress c (stretch c r) = r ∧
      ∀ x ∈ stretch c r, x = c ∨ x ∈ r := by
  induction r generalizing c with
  | nil => simp [stretch, compress, Dense]
  | cons x r ih =>
    obtain ⟨hx, hr⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨hp, hp'⟩ := List.pairwise_cons.mp h.2
    by_cases hx0 : x = 0
    · subst x
      obtain ⟨hd, hi, hm⟩ := ih c ⟨hr, hp'⟩
      simp only [stretch, ite_true]
      refine ⟨⟨List.forall_mem_cons.mpr ⟨le_rfl, hd.1⟩,
        List.pairwise_cons.mpr ⟨hd.1, hd.2⟩⟩, ?_, ?_⟩
      · simp [compress, hi]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · rcases hm x hx with h | hx
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ hx)
    · have hcx : c < x := hx.resolve_left hx0
      have hr' : Sparse x r := ⟨fun y hy => by
        rcases hp y hy with hx | hy0 | hxy
        · exact (hx0 hx).elim
        · exact Or.inl hy0
        · exact Or.inr hxy, hp'⟩
      obtain ⟨hd, hi, hm⟩ := ih x hr'
      simp only [stretch, ite_eq_right hx0]
      refine ⟨⟨List.forall_mem_cons.mpr ⟨hcx.le, fun y hy => hcx.le.trans (hd.1 y hy)⟩,
        List.pairwise_cons.mpr ⟨hd.1, hd.2⟩⟩, ?_, ?_⟩
      · simp [compress, hcx.ne', hi]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr (by simp)
        · rcases hm y hy with rfl | hy
          · exact Or.inr (by simp)
          · exact Or.inr (List.mem_cons_of_mem _ hy)

private theorem compress_spec (c : ℕ) (r : List ℕ) (h : Dense c r) :
    Sparse c (compress c r) ∧ stretch c (compress c r) = r ∧
      ∀ x ∈ compress c r, x = 0 ∨ x ∈ r := by
  induction r generalizing c with
  | nil => simp [compress, stretch, Sparse]
  | cons x r ih =>
    obtain ⟨hx, _⟩ := List.forall_mem_cons.mp h.1
    obtain ⟨hp, hp'⟩ := List.pairwise_cons.mp h.2
    obtain ⟨hs, hi, hm⟩ := ih x ⟨hp, hp'⟩
    by_cases hxc : x = c
    · subst x
      simp only [compress, ite_true]
      refine ⟨⟨List.forall_mem_cons.mpr ⟨Or.inl rfl, hs.1⟩,
        List.pairwise_cons.mpr ⟨fun _ _ => Or.inl rfl, hs.2⟩⟩, ?_, ?_⟩
      · simp [stretch, hi]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl rfl
        · rcases hm y hy with h | hy
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ hy)
    · have hcx : c < x := lt_of_le_of_ne hx (Ne.symm hxc)
      have hx0 : x ≠ 0 := by omega
      simp only [compress, ite_eq_right hxc]
      refine ⟨⟨List.forall_mem_cons.mpr ⟨Or.inr hcx, ?_⟩,
        List.pairwise_cons.mpr ⟨?_, hs.2⟩⟩, ?_, ?_⟩
      · intro y hy
        rcases hs.1 y hy with h | hxy
        · exact Or.inl h
        · exact Or.inr (hcx.trans hxy)
      · intro y hy
        rcases hs.1 y hy with h | hxy
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr hxy)
      · simp [stretch, hx0, hi]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr (by simp)
        · rcases hm y hy with h | hy
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ hy)

private def codeValue (a x : ℕ) : ℕ := if x = a then 0 else x + 1

private def uncodeValue (a x : ℕ) : ℕ := if x = 0 then a else x - 1

private def code (a : ℕ) (r : List ℕ) : List ℕ := r.map (codeValue a)

private def uncode (a : ℕ) (r : List ℕ) : List ℕ := r.map (uncodeValue a)

private theorem uncode_code_value (a x : ℕ) : uncodeValue a (codeValue a x) = x := by
  by_cases hx : x = a <;> simp [codeValue, uncodeValue, hx]

private theorem code_uncode_value (a x : ℕ) (hx : x ≤ a) :
    codeValue a (uncodeValue a x) = x := by
  by_cases hx0 : x = 0
  · simp [codeValue, uncodeValue, hx0]
  · have hxa : x - 1 ≠ a := by omega
    simp [codeValue, uncodeValue, hx0, hxa]
    omega

private theorem code_value_bound (a x : ℕ) (hx : x ≤ a) : codeValue a x ≤ a := by
  by_cases hxa : x = a <;> simp [codeValue, hxa]; omega

private theorem uncode_code (a : ℕ) (r : List ℕ) : uncode a (code a r) = r := by
  simp [uncode, code, List.map_map, Function.comp_def, uncode_code_value]

private theorem code_uncode (a : ℕ) (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a) :
    code a (uncode a r) = r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    have hx := hb x (by simp)
    have hr : ∀ y ∈ r, y ≤ a := fun y hy => hb y (by simp [hy])
    simpa [code, uncode, code_uncode_value a x hx] using congrArg (x :: ·) (ih hr)

private theorem valid_100_asc (a : ℕ) (r : List ℕ) :
    Valid true 0 a r ↔ (∀ x ∈ r, x ≤ a) ∧
      r.Pairwise (fun x y => x < a → y < a → x < y) := by
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨hb, (List.triplewise_cons.mp ht).1.imp_of_mem ?_⟩
    intro x y hx hy h
    have hx' := hb x hx
    have hy' := hb y hy
    simp [Allowed] at h ⊢
    omega
  · rintro ⟨hb, hp⟩
    refine ⟨hb, List.Triplewise.cons (hp.imp_of_mem ?_) ?_⟩
    · intro x y hx hy h
      have hx' := hb x hx
      have hy' := hb y hy
      simp [Allowed] at h ⊢
      omega
    · rw [List.triplewise_iff_getElem]
      intro i j k hij hjk hk
      have hi : i < r.length := by omega
      have hj : j < r.length := by omega
      have hx := hb _ (List.getElem_mem hi)
      have hy := hb _ (List.getElem_mem hj)
      have hz := hb _ (List.getElem_mem hk)
      have h := List.pairwise_iff_getElem.mp hp
      have h₁ := h i j hi hj hij
      have h₂ := h j k hj hk hjk
      have h₃ := h i k hi hk (hij.trans hjk)
      simp [Allowed] at h₁ h₂ h₃ ⊢
      omega

private theorem code_sparse (a : ℕ) (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a) :
    Sparse 0 (code a r) ↔ r.Pairwise (fun x y => x < a → y < a → x < y) := by
  have hzero : ∀ x ∈ code a r, x = 0 ∨ 0 < x := fun x _ => by omega
  rw [Sparse, and_iff_right hzero]
  simp only [code, List.pairwise_map]
  constructor
  · intro hp
    apply hp.imp_of_mem
    intro x y hx hy h hxa hya
    simp [codeValue, hxa.ne, hya.ne] at h
    omega
  · intro hp
    apply hp.imp_of_mem
    intro x y hx hy h
    have hx' := hb x hx
    have hy' := hb y hy
    by_cases hxa : x = a
    · simp [codeValue, hxa]
    · by_cases hya : y = a
      · simp [codeValue, hya]
      · have hxy := h (by omega) (by omega)
        simp [codeValue, hxa, hya]
        omega

private theorem code_dense (a : ℕ) (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a) :
    Dense 0 (code a r) ↔ r.Pairwise (fun x y => (y = a → x = a) ∧
      (x < a → y < a → x ≤ y)) := by
  have hzero : ∀ x ∈ code a r, 0 ≤ x := fun _ _ => Nat.zero_le _
  rw [Dense, and_iff_right hzero]
  simp only [code, List.pairwise_map]
  constructor
  · intro hp
    apply hp.imp_of_mem
    intro x y hx hy h
    constructor
    · intro hya
      subst y
      by_contra hxa
      simp [codeValue, hxa] at h
    · intro hxa hya
      simp [codeValue, hxa.ne, hya.ne] at h
      omega
  · intro hp
    apply hp.imp_of_mem
    intro x y hx hy h
    have hx' := hb x hx
    have hy' := hb y hy
    by_cases hya : y = a
    · have hxa := h.1 hya
      simp [codeValue, hxa, hya]
    · by_cases hxa : x = a
      · simp [codeValue, hxa]
      · have hxy := h.2 (by omega) (by omega)
        simp [codeValue, hxa, hya]
        omega

private def restore (a : ℕ) (f : List ℕ → List ℕ) (r : List ℕ) : List ℕ :=
  uncode a (f (code a r))

private theorem restore_mem (a : ℕ) (f : List ℕ → List ℕ) (r : List ℕ)
    (hm : ∀ x ∈ f (code a r), x = 0 ∨ x ∈ code a r) :
    ∀ x ∈ restore a f r, x = a ∨ x ∈ r := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases hm y hy with rfl | hy
  · exact Or.inl (by simp [uncodeValue])
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact Or.inr (by simpa [uncode_code_value] using hz)

private theorem operation_bound (a : ℕ) (f : List ℕ → List ℕ) (r : List ℕ)
    (hb : ∀ x ∈ r, x ≤ a) (hm : ∀ x ∈ f (code a r), x = 0 ∨ x ∈ code a r) :
    ∀ x ∈ f (code a r), x ≤ a := by
  intro x hx
  rcases hm x hx with rfl | hx
  · exact Nat.zero_le _
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact code_value_bound a y (hb y hy)

private theorem restore_bound (a : ℕ) (f : List ℕ → List ℕ) (r : List ℕ)
    (hb : ∀ x ∈ r, x ≤ a) (hm : ∀ x ∈ f (code a r), x = 0 ∨ x ∈ code a r) :
    ∀ x ∈ restore a f r, x ≤ a := by
  intro x hx
  rcases restore_mem a f r hm x hx with rfl | hx
  · exact le_rfl
  · exact hb x hx

private theorem fill_map : TailMap (fun a => restore a (stretch 0)) true 0 true 1 := by
  constructor
  · intro a r hr
    have hs := (code_sparse a r hr.1).mpr ((valid_100_asc a r).mp hr).2
    have hd := (stretch_spec 0 (code a r) hs).1
    have hm := (stretch_spec 0 (code a r) hs).2.2
    have hb := restore_bound a (stretch 0) r hr.1 hm
    apply (valid_101 true a _).mpr
    refine ⟨hb, (code_dense a _ hb).mp ?_⟩
    change Dense 0 (code a (uncode a (stretch 0 (code a r))))
    rw [code_uncode a _ (operation_bound a (stretch 0) r hr.1 hm)]
    exact hd
  · intro a r _
    simp [restore, code, uncode, stretch_length]
  · intro a r hr
    have hs := (code_sparse a r hr.1).mpr ((valid_100_asc a r).mp hr).2
    exact restore_mem a (stretch 0) r (stretch_spec 0 (code a r) hs).2.2

private theorem unfill_map : TailMap (fun a => restore a (compress 0)) true 1 true 0 := by
  constructor
  · intro a r hr
    have hd := (code_dense a r hr.1).mpr ((valid_101 true a r).mp hr).2
    have hs := (compress_spec 0 (code a r) hd).1
    have hm := (compress_spec 0 (code a r) hd).2.2
    have hb := restore_bound a (compress 0) r hr.1 hm
    apply (valid_100_asc a _).mpr
    refine ⟨hb, (code_sparse a _ hb).mp ?_⟩
    change Sparse 0 (code a (uncode a (compress 0 (code a r))))
    rw [code_uncode a _ (operation_bound a (compress 0) r hr.1 hm)]
    exact hs
  · intro a r _
    simp [restore, code, uncode, compress_length]
  · intro a r hr
    have hd := (code_dense a r hr.1).mpr ((valid_101 true a r).mp hr).2
    exact restore_mem a (compress 0) r (compress_spec 0 (code a r) hd).2.2

private theorem unfill_fill (a : ℕ) (r : List ℕ) (hr : Valid true 0 a r) :
    restore a (compress 0) (restore a (stretch 0) r) = r := by
  have hs := (code_sparse a r hr.1).mpr ((valid_100_asc a r).mp hr).2
  have h := stretch_spec 0 (code a r) hs
  simp only [restore]
  rw [code_uncode a _ (operation_bound a (stretch 0) r hr.1 h.2.2), h.2.1, uncode_code]

private theorem fill_unfill (a : ℕ) (r : List ℕ) (hr : Valid true 1 a r) :
    restore a (stretch 0) (restore a (compress 0) r) = r := by
  have hd := (code_dense a r hr.1).mpr ((valid_101 true a r).mp hr).2
  have h := compress_spec 0 (code a r) hd
  simp only [restore]
  rw [code_uncode a _ (operation_bound a (compress 0) r hr.1 h.2.2), h.2.1, uncode_code]

private theorem split_initial (a : ℕ) (r : List ℕ) (hb : ∀ x ∈ r, x ≤ a) :
    ∃ u w, r = u ++ w ∧ (∀ x ∈ u, x = a) ∧
      (w = [] ∨ ∃ x t, w = x :: t ∧ x < a) := by
  induction r with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons x r ih =>
    by_cases hx : x = a
    · obtain ⟨u, w, he, hu, hw⟩ := ih (fun y hy => hb y (by simp [hy]))
      exact ⟨x :: u, w, by simp [he], by simpa using And.intro hx hu, hw⟩
    · exact ⟨[], x :: r, rfl, by simp,
        Or.inr ⟨x, r, rfl, lt_of_le_of_ne (hb x (by simp)) hx⟩⟩

private def Form (a : ℕ) (v : List ℕ) (c : ℕ) (s : ℕ) : Prop :=
  c < a ∧ (∀ x ∈ v, c < x ∧ x < a) ∧ v.Pairwise (fun x y => y < x) ∧ (s = 0 ∨ v = [])

private theorem form_100 (a : ℕ) (r : List ℕ) (hr : Valid false 0 a r) :
    (∃ k, r = List.replicate k a) ∨ ∃ k v c s, Form a v c s ∧
      r = List.replicate k a ++ (v ++ [c]) ++ List.replicate s a := by
  obtain ⟨hb, ht⟩ := hr
  obtain ⟨u, w, heq, hu, hw⟩ := split_initial a r hb
  rcases hw with rfl | ⟨x, t, rfl, hxa⟩
  · have heq' : r = u := by simpa using heq
    exact Or.inl ⟨u.length, heq'.trans (List.eq_replicate_of_mem hu)⟩
  · have hbw : ∀ y ∈ x :: t, y ≤ a :=
      (List.forall_mem_append.mp (heq ▸ hb)).2
    have hp : (x :: t).Pairwise (Allowed false 0 a) :=
      (List.pairwise_append.mp (heq ▸ (List.triplewise_cons.mp ht).1)).2.1
    have hta : ((a :: u) ++ x :: t).Triplewise (Allowed false 0) := by
      simpa only [List.cons_append] using (heq ▸ ht : (a :: (u ++ x :: t)).Triplewise _)
    have htw : (x :: t).Triplewise (Allowed false 0) :=
      (List.triplewise_append.mp hta).2.1
    have hsuffix : t.Pairwise (fun y z => y = a → z = a) := by
      apply (List.triplewise_cons.mp htw).1.imp_of_mem
      intro y z hy hz h hya
      have hz' := hbw z (by simp [hz])
      have hzpair := (List.pairwise_cons.mp hp).1 z hz
      simp [Allowed] at h hzpair
      omega
    have hbr : ∀ y ∈ t.reverse, y ≤ a := fun y hy => hbw y
      (List.mem_cons_of_mem _ (List.mem_reverse.mp hy))
    have hrev : t.reverse.Pairwise (fun y z => z = a → y = a) := by
      simpa [List.pairwise_reverse] using hsuffix
    obtain ⟨z, w, he, hz, hw⟩ := split_equal a t.reverse hbr hrev
    have hte : t = w.reverse ++ z.reverse := by
      simpa using congrArg List.reverse he
    let low := x :: w.reverse
    have hlow : ∀ y ∈ low, y < a := List.forall_mem_cons.mpr
      ⟨hxa, fun y hy => hw y (List.mem_reverse.mp hy)⟩
    have hpl : low.Pairwise (Allowed false 0 a) := by
      have he' : x :: t = low ++ z.reverse := by rw [hte]; rfl
      exact (List.pairwise_append.mp (he' ▸ hp)).1
    have hdec : low.Pairwise (fun y z => z < y) := by
      apply hpl.imp_of_mem
      intro y z hy hz h
      have hy' := hlow y hy
      have hz' := hlow z hz
      simp [Allowed] at h
      omega
    have hs : z = [] ∨ w = [] := by
      cases z with
      | nil => exact Or.inl rfl
      | cons z zs =>
        right
        by_contra hwne
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil w hwne
        have hz' : z = a := hz z (by simp)
        have hy' := hw y hy
        have he' : x :: t = low ++ (z :: zs).reverse := by rw [hte]; rfl
        have hcross := (List.triplewise_append.mp (he' ▸ htw)).2.2.2
        have hpair := List.pairwise_cons.mp
          (hcross z (List.mem_reverse.mpr (by simp)))
        have h := hpair.1 y (List.mem_reverse.mpr hy)
        have hxy := (List.pairwise_cons.mp hdec).1 y (List.mem_reverse.mpr hy)
        simp [Allowed, hz'] at h
        omega
    have hne : low ≠ [] := by simp [low]
    let c := low.getLast hne
    let v := low.dropLast
    have hvc : v ++ [c] = low := List.dropLast_append_getLast hne
    have hvp : v.Pairwise (fun y z => z < y) :=
      (List.pairwise_append.mp (hvc.symm ▸ hdec)).1
    have hvc' : ∀ y ∈ v, c < y := by
      intro y hy
      exact (List.pairwise_append.mp (hvc.symm ▸ hdec)).2.2 y hy c (by simp)
    have hc : c < a := hlow c (List.getLast_mem hne)
    have hva : ∀ y ∈ v, y < a := fun y hy => hlow y (List.mem_of_mem_dropLast hy)
    refine Or.inr ⟨u.length, v, c, z.length, ⟨hc, fun y hy => ⟨hvc' y hy, hva y hy⟩,
      hvp, ?_⟩, ?_⟩
    · rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [v, low])
    · rw [heq, hte]
      change u ++ (low ++ z.reverse) = _
      rw [← hvc, List.eq_replicate_of_mem hu, List.eq_replicate_of_mem hz,
        List.reverse_replicate]
      simp [List.append_assoc]

private theorem last_repeats (l : List ℕ) (hne : l ≠ [])
    (hs : l.Pairwise (fun x y => y ≤ x))
    (ht : l.Triplewise (fun x y z => x = y → x ≤ z)) :
    ∃ v c k, l = v ++ List.replicate (k + 1) c ∧
      v.Pairwise (fun x y => y < x) ∧ ∀ x ∈ v, c < x := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons x l ih =>
    cases l with
    | nil => exact ⟨[], x, 0, rfl, by simp, by simp⟩
    | cons y l =>
      have hyl := (List.pairwise_cons.mp hs).2
      have htl := (List.triplewise_cons.mp ht).2
      have hyx := (List.pairwise_cons.mp hs).1 y (by simp)
      by_cases hxy : x = y
      · have heq : x :: y :: l = List.replicate (l.length + 2) x := by
          apply List.eq_replicate_of_mem
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rfl
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hxy.symm
            · have hle := (List.pairwise_cons.mp hs).1 z (by simp [hz])
              have hge := (List.pairwise_cons.mp (List.triplewise_cons.mp ht).1).1 z hz hxy
              omega
        exact ⟨[], x, l.length + 1, by simpa [Nat.add_assoc] using heq, by simp, by simp⟩
      · obtain ⟨v, c, k, heq, hv, hc⟩ := ih (by simp) hyl htl
        have hlt : ∀ z ∈ y :: l, z < x := by
          intro z hz
          have hle : z ≤ y := by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact le_rfl
            · exact (List.pairwise_cons.mp hyl).1 z hz
          omega
        have hcm : c ∈ y :: l := by rw [heq]; simp
        refine ⟨x :: v, c, k, by simp [heq],
          List.pairwise_cons.mpr ⟨?_, hv⟩, List.forall_mem_cons.mpr ⟨hlt c hcm, hc⟩⟩
        intro z hz
        exact hlt z (heq ▸ List.mem_append_left _ hz)

private theorem form_110 (a : ℕ) (r : List ℕ) (hr : Valid false 2 a r) :
    (∃ k, r = List.replicate k a) ∨ ∃ k v c s, Form a v c s ∧
      r = (v ++ List.replicate (k + 1) c) ++ List.replicate s a := by
  have hpa := (List.triplewise_cons.mp hr.2).1
  have hsuffix : r.Pairwise (fun x y => x = a → y = a) := by
    apply hpa.imp_of_mem
    intro x y hx hy h hxa
    have hy' := hr.1 y hy
    simp [Allowed] at h
    omega
  have hrev : r.reverse.Pairwise (fun x y => y = a → x = a) := by
    simpa [List.pairwise_reverse] using hsuffix
  obtain ⟨z, w, he, hz, hw⟩ := split_equal a r.reverse
    (fun x hx => hr.1 x (List.mem_reverse.mp hx)) hrev
  let low := w.reverse
  have heq : r = low ++ z.reverse := by simpa [low] using congrArg List.reverse he
  have hlow : ∀ x ∈ low, x < a := fun x hx => hw x (List.mem_reverse.mp hx)
  by_cases hl : low = []
  · refine Or.inl ⟨z.length, ?_⟩
    rw [heq, hl, List.nil_append, List.eq_replicate_of_mem hz, List.reverse_replicate]
    simp
  · have hp : low.Pairwise (Allowed false 2 a) :=
      (List.pairwise_append.mp (heq ▸ hpa)).1
    have hdec : low.Pairwise (fun x y => y ≤ x) := by
      apply hp.imp_of_mem
      intro x y hx hy h
      have hx' := hlow x hx
      have hy' := hlow y hy
      simp [Allowed] at h
      omega
    have htail := (List.triplewise_cons.mp hr.2).2
    have htrip : low.Triplewise (fun x y z => x = y → x ≤ z) := by
      apply ((List.triplewise_append.mp (heq ▸ htail)).1).imp
      intro x y z h
      simpa [Allowed] using h.2.2.2
    obtain ⟨v, c, k, hvc, hv, hc⟩ := last_repeats low hl hdec htrip
    have hcm : c ∈ low := by rw [hvc]; simp
    have hvm : ∀ x ∈ v, x ∈ low := fun x hx => hvc ▸ List.mem_append_left _ hx
    have hcase : z = [] ∨ v = [] := by
      cases z with
      | nil => exact Or.inl rfl
      | cons z zs =>
        right
        by_contra hvne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil v hvne
        have hz' := hz z (by simp)
        have hcross := (List.triplewise_append.mp (heq ▸ htail)).2.2.2
        have hpair := hcross z (List.mem_reverse.mpr (by simp))
        have h := (List.pairwise_append.mp (hvc ▸ hpair)).2.2 x hx c (by simp)
        have hcx := hc x hx
        have hxa := hlow x (hvm x hx)
        simp [Allowed, hz'] at h
        omega
    refine Or.inr ⟨k, v, c, z.length, ⟨hlow c hcm,
      fun x hx => ⟨hc x hx, hlow x (hvm x hx)⟩, hv, ?_⟩, ?_⟩
    · rcases hcase with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h
    · rw [heq, hvc, List.eq_replicate_of_mem hz, List.reverse_replicate]
      simp

private theorem increasing_triples (asc : Bool) (mode : Fin 3) (l : List ℕ)
    (hp : l.Pairwise (· ≤ ·)) : l.Triplewise (Allowed asc mode) := by
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  have h := List.pairwise_iff_getElem.mp hp
  have h₁ := h i j (by omega) (by omega) hij
  have h₂ := h j k (by omega) hk hjk
  cases asc <;> fin_cases mode <;> simp [Allowed] <;> omega

private theorem constant_triples (asc : Bool) (mode : Fin 3) (a k : ℕ) :
    (List.replicate k a).Triplewise (Allowed asc mode) :=
  increasing_triples asc mode _ (by simp [List.pairwise_replicate])

private theorem strict_triples (mode : Fin 3) (l : List ℕ)
    (hp : l.Pairwise (fun x y => y < x)) : l.Triplewise (Allowed false mode) := by
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  have h := List.pairwise_iff_getElem.mp hp
  have h₁ := h i j (by omega) (by omega) hij
  have h₂ := h j k (by omega) hk hjk
  fin_cases mode <;> simp [Allowed] <;> omega

private theorem strict_low_100 (a k : ℕ) (l : List ℕ) (hb : ∀ x ∈ l, x < a)
    (hp : l.Pairwise (fun x y => y < x)) :
    Valid false 0 a (List.replicate k a ++ l) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.eq_of_mem_replicate hx) ▸ le_rfl
    · exact (hb x hx).le
  · have h : ((a :: List.replicate k a) ++ l).Triplewise (Allowed false 0) := by
      refine List.triplewise_append.mpr ⟨?_, strict_triples 0 l hp, ?_, ?_⟩
      · simpa [List.replicate_succ] using constant_triples false 0 a (k + 1)
      · intro x hx
        have hxa : x = a := List.eq_of_mem_replicate (n := k + 1) hx
        subst x
        apply hp.imp_of_mem
        intro y z hy hz hyz
        have hy' := hb y hy
        have hz' := hb z hz
        simp [Allowed]
        omega
      · intro z hz
        apply List.pairwise_of_forall_mem_list
        intro x hx y hy
        have hx' : x = a := List.eq_of_mem_replicate (n := k + 1) hx
        have hy' : y = a := List.eq_of_mem_replicate (n := k + 1) hy
        subst x y
        simp [Allowed]
    simpa only [List.cons_append] using h

private theorem repeated_low_110 (a c k : ℕ) (v : List ℕ) (hc : c < a)
    (hb : ∀ x ∈ v, c < x ∧ x < a) (hv : v.Pairwise (fun x y => y < x)) :
    Valid false 2 a (v ++ List.replicate (k + 1) c) := by
  have hall : ∀ x ∈ v ++ List.replicate (k + 1) c, x < a := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hb x hx).2
    · exact (List.eq_of_mem_replicate hx) ▸ hc
  have hsort : (v ++ List.replicate (k + 1) c).Pairwise (fun x y => y ≤ x) := by
    refine List.pairwise_append.mpr ⟨hv.imp (fun h => h.le), by simp, ?_⟩
    intro x hx y hy
    have hy' := List.eq_of_mem_replicate hy
    subst y
    exact (hb x hx).1.le
  refine ⟨fun x hx => (hall x hx).le, List.Triplewise.cons (hsort.imp_of_mem ?_) ?_⟩
  · intro x y hx hy h
    have hx' := hall x hx
    have hy' := hall y hy
    simp [Allowed]
    omega
  · refine List.triplewise_append.mpr ⟨strict_triples 2 v hv,
      constant_triples false 2 c (k + 1), ?_, ?_⟩
    · intro x hx
      apply List.pairwise_of_forall_mem_list
      intro y hy z hz
      have hy' := List.eq_of_mem_replicate hy
      have hz' := List.eq_of_mem_replicate hz
      have hcx := (hb x hx).1
      subst y z
      simp [Allowed]
      omega
    · intro z hz
      have hz' := List.eq_of_mem_replicate hz
      subst z
      apply hv.imp_of_mem
      intro x y hx hy hxy
      have hcx := (hb x hx).1
      have hcy := (hb y hy).1
      simp [Allowed]
      omega

private theorem single_low_100 (a c k s : ℕ) (hc : c < a) :
    Valid false 0 a (List.replicate k a ++ [c] ++ List.replicate s a) := by
  have htail : (c :: List.replicate s a).Pairwise (· ≤ ·) := by
    simp only [List.pairwise_cons]
    exact ⟨fun x hx => (List.eq_of_mem_replicate hx) ▸ hc.le, by simp⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact (List.eq_of_mem_replicate hx) ▸ le_rfl
    · exact hc.le
    · exact (List.eq_of_mem_replicate hx) ▸ le_rfl
  · have h : ((a :: List.replicate k a) ++ (c :: List.replicate s a)).Triplewise
        (Allowed false 0) := by
      refine List.triplewise_append.mpr ⟨?_, increasing_triples false 0 _ htail, ?_, ?_⟩
      · simpa [List.replicate_succ] using constant_triples false 0 a (k + 1)
      · intro x hx
        have hx' : x = a := List.eq_of_mem_replicate (n := k + 1) hx
        subst x
        refine List.pairwise_cons.mpr ⟨?_, ?_⟩
        · intro y hy
          have hy' := List.eq_of_mem_replicate hy
          subst y
          simp [Allowed]
          omega
        · simp [List.pairwise_replicate, Allowed]
      · intro z hz
        apply List.pairwise_of_forall_mem_list
        intro x hx y hy
        have hx' : x = a := List.eq_of_mem_replicate (n := k + 1) hx
        have hy' : y = a := List.eq_of_mem_replicate (n := k + 1) hy
        subst x y
        simp [Allowed]
    simpa [List.cons_append, List.append_assoc] using h

private theorem single_low_110 (a c k s : ℕ) (hc : c < a) :
    Valid false 2 a (List.replicate (k + 1) c ++ List.replicate s a) := by
  have hsort : (List.replicate (k + 1) c ++ List.replicate s a).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨by simp, by simp, ?_⟩
    intro x hx y hy
    exact (List.eq_of_mem_replicate hx) ▸ (List.eq_of_mem_replicate hy) ▸ hc.le
  have hall : ∀ x ∈ List.replicate (k + 1) c ++ List.replicate s a, x = c ∨ x = a := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.eq_of_mem_replicate hx)
    · exact Or.inr (List.eq_of_mem_replicate hx)
  refine ⟨fun x hx => by rcases hall x hx with rfl | rfl <;> omega,
    List.Triplewise.cons (hsort.imp_of_mem ?_) (increasing_triples false 2 _ hsort)⟩
  intro x y hx hy hxy
  rcases hall x hx with rfl | rfl <;> rcases hall y hy with rfl | rfl <;>
    simp [Allowed] <;> omega

private theorem form_100_valid (a k c s : ℕ) (v : List ℕ) (h : Form a v c s) :
    Valid false 0 a (List.replicate k a ++ (v ++ [c]) ++ List.replicate s a) := by
  rcases h.2.2.2 with rfl | rfl
  · simp only [List.replicate_zero, List.append_nil]
    apply strict_low_100 a k (v ++ [c])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (h.2.1 x hx).2
      · have hx' : x = c := by simpa using hx
        exact hx' ▸ h.1
    · refine List.pairwise_append.mpr ⟨h.2.2.1, by simp, ?_⟩
      intro x hx y hy
      have hy' : y = c := by simpa using hy
      subst y
      exact (h.2.1 x hx).1
  · simpa using single_low_100 a c k s h.1

private theorem form_110_valid (a k c s : ℕ) (v : List ℕ) (h : Form a v c s) :
    Valid false 2 a ((v ++ List.replicate (k + 1) c) ++ List.replicate s a) := by
  rcases h.2.2.2 with rfl | rfl
  · simpa using repeated_low_110 a c k v h.1 h.2.1 h.2.2.1
  · simpa using single_low_110 a c k s h.1

private def shift (a : ℕ) (r : List ℕ) : List ℕ :=
  let u := r.takeWhile (· = a)
  let w := r.dropWhile (· = a)
  let v := w.takeWhile (· < a)
  if v = [] then r else v ++ List.replicate u.length (v.getLastD a) ++ w.dropWhile (· < a)

private def unshift (a : ℕ) (r : List ℕ) : List ℕ :=
  let l := r.takeWhile (· < a)
  let c := l.getLastD a
  if l = [] then r else
    List.replicate ((l.dropWhile (· ≠ c)).length - 1) a ++
      l.takeWhile (· ≠ c) ++ [c] ++ r.dropWhile (· < a)

private theorem initial_cut (a : ℕ) (u v z : List ℕ) (hu : ∀ x ∈ u, x = a)
    (hv : ∀ x ∈ v, x < a) (hne : v ≠ []) :
    (u ++ (v ++ z)).takeWhile (· = a) = u ∧
      (u ++ (v ++ z)).dropWhile (· = a) = v ++ z := by
  cases v with
  | nil => exact (hne rfl).elim
  | cons x v =>
    have hx := hv x (by simp)
    rw [List.takeWhile_append_of_pos (fun y hy => decide_eq_true (hu y hy)),
      List.dropWhile_append_of_pos (fun y hy => decide_eq_true (hu y hy))]
    simp [hx.ne]

private theorem low_cut (a s : ℕ) (v : List ℕ) (hv : ∀ x ∈ v, x < a) :
    (v ++ List.replicate s a).takeWhile (· < a) = v ∧
      (v ++ List.replicate s a).dropWhile (· < a) = List.replicate s a := by
  rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx)),
    List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx))]
  simp

private theorem shift_replicate (a k : ℕ) : shift a (List.replicate k a) = List.replicate k a := by
  simp [shift]

private theorem unshift_replicate (a k : ℕ) :
    unshift a (List.replicate k a) = List.replicate k a := by
  simp [unshift]

private theorem shift_form (a k c s : ℕ) (v : List ℕ) (hc : c < a)
    (hv : ∀ x ∈ v, c < x ∧ x < a) :
    shift a (List.replicate k a ++ (v ++ [c]) ++ List.replicate s a) =
      (v ++ List.replicate (k + 1) c) ++ List.replicate s a := by
  let l := v ++ [c]
  have hl : ∀ x ∈ l, x < a := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hv x hx).2
    · have hx' : x = c := by simpa using hx
      exact hx' ▸ hc
  have hne : l ≠ [] := by simp [l]
  have hi := initial_cut a (List.replicate k a) l (List.replicate s a)
    (fun x hx => List.eq_of_mem_replicate hx) hl hne
  have hlow := low_cut a s l hl
  change shift a (List.replicate k a ++ l ++ List.replicate s a) = _
  simp only [shift, List.append_assoc, hi.1, hi.2, hlow.1, hlow.2, List.length_replicate,
    ite_eq_right hne]
  rw [List.getLastD_concat]
  simp [l, List.replicate_succ, List.append_assoc]

private theorem unshift_form (a k c s : ℕ) (v : List ℕ) (hc : c < a)
    (hv : ∀ x ∈ v, c < x ∧ x < a) :
    unshift a ((v ++ List.replicate (k + 1) c) ++ List.replicate s a) =
      List.replicate k a ++ (v ++ [c]) ++ List.replicate s a := by
  let l := v ++ List.replicate (k + 1) c
  have hl : ∀ x ∈ l, x < a := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hv x hx).2
    · exact (List.eq_of_mem_replicate hx) ▸ hc
  have hlow := low_cut a s l hl
  have hne : l ≠ [] := by simp [l]
  have hlast : l.getLastD a = c := by
    change (v ++ List.replicate (k + 1) c).getLastD a = c
    rw [List.replicate_succ', ← List.append_assoc, List.getLastD_concat]
  have hcuts : l.takeWhile (· ≠ c) = v ∧
      l.dropWhile (· ≠ c) = List.replicate (k + 1) c := by
    rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx).1.ne'),
      List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx).1.ne')]
    simp
  change unshift a (l ++ List.replicate s a) = _
  simp only [unshift, hlow.1, hlow.2, hlast, ite_eq_right hne, hcuts.1, hcuts.2,
    List.length_replicate, Nat.add_sub_cancel]
  simp [List.append_assoc]

private theorem valid_replicate (asc : Bool) (mode : Fin 3) (a k : ℕ) :
    Valid asc mode a (List.replicate k a) := by
  refine ⟨fun x hx => (List.eq_of_mem_replicate hx) ▸ le_rfl, ?_⟩
  simpa [List.replicate_succ] using constant_triples asc mode a (k + 1)

private theorem shift_map : TailMap shift false 0 false 2 := by
  constructor
  · intro a r hr
    rcases form_100 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [shift_replicate]
      exact valid_replicate false 2 a k
    · rw [shift_form a k c s v h.1 h.2.1]
      exact form_110_valid a k c s v h
  · intro a r hr
    rcases form_100 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [shift_replicate]
    · rw [shift_form a k c s v h.1 h.2.1]
      simp
      omega
  · intro a r hr x hx
    rcases form_100 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [shift_replicate] at hx
      exact Or.inl (List.eq_of_mem_replicate hx)
    · rw [shift_form a k c s v h.1 h.2.1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inr (by simp [hx])
        · have hx' := List.eq_of_mem_replicate hx
          subst x
          exact Or.inr (by simp)
      · exact Or.inl (List.eq_of_mem_replicate hx)

private theorem unshift_map : TailMap unshift false 2 false 0 := by
  constructor
  · intro a r hr
    rcases form_110 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [unshift_replicate]
      exact valid_replicate false 0 a k
    · rw [unshift_form a k c s v h.1 h.2.1]
      exact form_100_valid a k c s v h
  · intro a r hr
    rcases form_110 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [unshift_replicate]
    · rw [unshift_form a k c s v h.1 h.2.1]
      simp
      omega
  · intro a r hr x hx
    rcases form_110 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
    · rw [unshift_replicate] at hx
      exact Or.inl (List.eq_of_mem_replicate hx)
    · rw [unshift_form a k c s v h.1 h.2.1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl (List.eq_of_mem_replicate hx)
        · rcases List.mem_append.mp hx with hx | hx
          · exact Or.inr (by simp [hx])
          · have hx' : x = c := by simpa using hx
            subst x
            exact Or.inr (by simp)
      · exact Or.inl (List.eq_of_mem_replicate hx)

private theorem unshift_shift (a : ℕ) (r : List ℕ) (hr : Valid false 0 a r) :
    unshift a (shift a r) = r := by
  rcases form_100 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
  · rw [shift_replicate, unshift_replicate]
  · rw [shift_form a k c s v h.1 h.2.1, unshift_form a k c s v h.1 h.2.1]

private theorem shift_unshift (a : ℕ) (r : List ℕ) (hr : Valid false 2 a r) :
    shift a (unshift a r) = r := by
  rcases form_110 a r hr with ⟨k, rfl⟩ | ⟨k, v, c, s, h, rfl⟩
  · rw [unshift_replicate, shift_replicate]
  · rw [unshift_form a k c s v h.1 h.2.1, shift_form a k c s v h.1 h.2.1]

end FiveClasses

@[expose] public section

open FiveClasses in
/-- **I-Wilf equivalences among five-pattern sets containing $010$, $102$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For a pattern
$\tau$ let $A_\tau = \{010, \tau, 102, 120, 201\}$ and $A'_\tau = \{010, \tau, 102, 120, 210\}$,
and let $B = \{010, 101, 102, 120, 201\}$. Then for every $n \ge 0$,
$|I_n(A_{100})| = |I_n(A_{110})|$ and
$|I_n(A'_{100})| = |I_n(A'_{101})| = |I_n(A'_{110})| = |I_n(B)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 9 (`integers-2024-A76-thm-9`). -/
public theorem invSeq_wilf_010_102_120_five_classes :
    invSeqAvoidCount ({![0, 1, 0], ![1, 0, 0], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 0], ![1, 1, 0], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 1, 0], ![1, 0, 0], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 0], ![1, 1, 0], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 1, 0], ![1, 1, 0], ![1, 0, 2], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ)) := by
  have h₁ := count_eq shift unshift false 0 false 2 shift_map unshift_map
    unshift_shift shift_unshift
  have h₂ := count_eq (fun a => restore a (stretch 0)) (fun a => restore a (compress 0))
    true 0 true 1 fill_map unfill_map unfill_fill fill_unfill
  have h₃ := count_eq turn turn true 1 false 1 (turn_map true) (turn_map false)
    (turn_inverse true) (turn_inverse false)
  have h₄ := count_eq (fun _ r => r.reverse) (fun _ r => r.reverse) false 1 true 2
    reverse_map reverse_map' (fun _ r _ => List.reverse_reverse r)
    (fun _ r _ => List.reverse_reverse r)
  exact ⟨h₁, h₂, h₃.trans h₄, h₄.symm⟩

end

end MetaMathlibExt
