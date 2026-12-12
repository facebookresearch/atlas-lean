/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
import MathlibExt.GroupTheory.Perm.Cycle.BlockInterchange
import MathlibExt.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Block-interchange distance to the identity

For the cycle-count method, see D. A. Christie, *Sorting permutations by block-interchanges*,
Information Processing Letters **60** (1996), pp. 165–169. The argument here connects
relative cyclic successors to the exact block exchanges and budget test in this library.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Equiv.Perm

namespace Cslib.Complexity.PermutationConsensus

open Equiv.Perm.CycleSplice

/- A circular word on `Fin (n + 1)`, with the distinguished letter `0` first. -/
private def word (n : ℕ) (a : List ℕ) : List (Fin (n + 1)) :=
  (0 :: a).map fun x => ⟨x % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/- Cycle deficiency of the word's permutation relative to the increasing word. -/
private noncomputable def wordDeficiency (n : ℕ) (a : List ℕ) : ℕ :=
  deficiency ((word n (List.range' 1 n)).formPerm⁻¹ * (word n a).formPerm)

private lemma formPerm_map_embedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (l : List α) : (l.map e).formPerm = viaEmbeddingHom e l.formPerm := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simp only [List.map_cons, List.formPerm_cons_cons, map_mul]
      rw [viaEmbeddingHom_swap]
      exact congrArg (swap (e x) (e y) * ·) (by simpa only [List.map_cons] using ih)

private lemma disjoint_viaEmbeddingHom {α β γ : Type*} {e : α ↪ γ} {f : β ↪ γ}
    (h : ∀ x y, e x ≠ f y) (p : Perm α) (q : Perm β) :
    Perm.Disjoint (viaEmbeddingHom e p) (viaEmbeddingHom f q) := by
  intro z
  by_cases hz : z ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hz
    exact Or.inr (viaEmbedding_apply_of_notMem q f _ (fun ⟨y, hy⟩ => h x y hy.symm))
  · exact Or.inl (viaEmbedding_apply_of_notMem p e _ hz)

private lemma deficiency_viaEmbeddingHom {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ↪ β) (p : Perm α) :
    deficiency (viaEmbeddingHom e p) = deficiency p := by
  classical
  simp only [deficiency, viaEmbeddingHom_apply, viaEmbedding, cycleType_extendDomain]

private def unionEquiv (m n : ℕ) : Fin (m + 1) ⊕ Fin (n + 1) ≃ Fin (m + n + 1 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def leftEmbed (m n : ℕ) : Fin (m + 1) ↪ Fin (m + n + 1 + 1) :=
  Function.Embedding.inl.trans (unionEquiv m n).toEmbedding

private def rightEmbed (m n : ℕ) : Fin (n + 1) ↪ Fin (m + n + 1 + 1) :=
  Function.Embedding.inr.trans (unionEquiv m n).toEmbedding

private lemma left_ne_right (m n : ℕ) (x : Fin (m + 1)) (y : Fin (n + 1)) :
    leftEmbed m n x ≠ rightEmbed m n y := by
  intro h
  have h' : Sum.inl x = Sum.inr y := (unionEquiv m n).injective h
  cases h'

private lemma word_bound {n x : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n))
    (hx : x ∈ 0 :: a) : x < n + 1 := by
  have h : x ∈ List.range' 0 (n + 1) := (ha.cons 0).mem_iff.mp hx
  simpa using (List.mem_range'_1.mp h).2

private lemma word_nodup {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n)) :
    (word n a).Nodup := by
  have h : (0 :: a).Nodup := (ha.cons 0).nodup_iff.mpr
    (show (List.range' 0 (n + 1)).Nodup from List.nodup_range')
  apply h.map_on
  intro x hx y hy hxy
  simpa only [Nat.mod_eq_of_lt (word_bound ha hx), Nat.mod_eq_of_lt (word_bound ha hy)]
    using congrArg Fin.val hxy

private lemma word_union {m n : ℕ} {a b : List ℕ} (ha : a.Perm (List.range' 1 m))
    (hb : b.Perm (List.range' 1 n)) :
    word (m + n + 1) (a ++ ((m + 1) :: b.map ((m + 1) + ·))) =
      (word m a).map (leftEmbed m n) ++ (word n b).map (rightEmbed m n) := by
  have hsplit : 0 :: (a ++ ((m + 1) :: b.map ((m + 1) + ·))) =
      (0 :: a) ++ (0 :: b).map ((m + 1) + ·) := by simp
  simp only [word, hsplit, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro x hx
    have h := word_bound ha hx
    apply Fin.ext
    change x % (m + n + 1 + 1) = x % (m + 1)
    rw [Nat.mod_eq_of_lt (by omega : x < m + n + 1 + 1), Nat.mod_eq_of_lt h]
  · apply List.map_congr_left
    intro x hx
    have h := word_bound hb hx
    apply Fin.ext
    change (m + 1 + x) % (m + n + 1 + 1) = m + 1 + x % (n + 1)
    rw [Nat.mod_eq_of_lt (by omega : m + 1 + x < m + n + 1 + 1), Nat.mod_eq_of_lt h]

private lemma formPerm_word_union {m n : ℕ} {a b : List ℕ} (ha : a.Perm (List.range' 1 m))
    (hb : b.Perm (List.range' 1 n)) :
    (word (m + n + 1) (a ++ ((m + 1) :: b.map ((m + 1) + ·)))).formPerm =
      swap (leftEmbed m n 0) (rightEmbed m n 0) *
        (viaEmbeddingHom (leftEmbed m n) (word m a).formPerm *
          viaEmbeddingHom (rightEmbed m n) (word n b).formPerm) := by
  rw [word_union ha hb, ← formPerm_map_embedding, ← formPerm_map_embedding]
  have h : ((word m a).map (leftEmbed m n) ++ (word n b).map (rightEmbed m n)).Nodup := by
    refine List.nodup_append.mpr ⟨(word_nodup ha).map (leftEmbed m n).injective,
      (word_nodup hb).map (rightEmbed m n).injective, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact left_ne_right m n i j
  simp only [word, List.map_cons, Nat.zero_mod] at h ⊢
  exact formPerm_append_heads _ _ _ _ h

private lemma range'_union (m n : ℕ) :
    List.range' 1 (m + n + 1) =
      List.range' 1 m ++ ((m + 1) :: (List.range' 1 n).map ((m + 1) + ·)) := by
  rw [show m + n + 1 = m + (n + 1) by omega, ← List.range'_append_1, List.map_add_range',
    Nat.add_comm 1 m]
  rfl

/- The separator joins the two circular words by the same head swap in both the given
order and the increasing order. The swap cancels in the relative permutation, leaving
independent relative permutations on the two summands. -/
private theorem deficiency_separatedUnion (a b : List ℕ) (ha : a.Perm (List.range' 1 a.length))
    (hb : b.Perm (List.range' 1 b.length)) :
    wordDeficiency (a.length + b.length + 1)
      (a ++ ((a.length + 1) :: b.map (fun x => a.length + 1 + x))) =
      wordDeficiency a.length a + wordDeficiency b.length b := by
  let m := a.length
  let n := b.length
  let L := viaEmbeddingHom (leftEmbed m n)
  let R := viaEmbeddingHom (rightEmbed m n)
  let A := (word m (List.range' 1 m)).formPerm
  let B := (word n (List.range' 1 n)).formPerm
  let C := (word m a).formPerm
  let D := (word n b).formPerm
  change wordDeficiency (m + n + 1) (a ++ ((m + 1) :: b.map ((m + 1) + ·))) = _
  unfold wordDeficiency
  rw [range'_union m n, formPerm_word_union (List.Perm.refl _) (List.Perm.refl _),
    formPerm_word_union ha hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  change deficiency ((L A * R B)⁻¹ * (L C * R D)) =
    deficiency (A⁻¹ * C) + deficiency (B⁻¹ * D)
  have hc : Commute (R B)⁻¹ (L (A⁻¹ * C)) :=
    (disjoint_viaEmbeddingHom (left_ne_right m n) (A⁻¹ * C) B).symm.inv_left.commute
  rw [mul_inv_rev]
  calc
    _ = deficiency ((R B)⁻¹ * L (A⁻¹ * C) * R D) := by
      simp only [map_mul, map_inv, mul_assoc]
    _ = deficiency (L (A⁻¹ * C) * R (B⁻¹ * D)) := by
      rw [hc.eq, map_mul R, map_inv R, mul_assoc]
    _ = _ := by
      rw [deficiency_disjoint (disjoint_viaEmbeddingHom (left_ne_right m n) _ _),
        deficiency_viaEmbeddingHom, deficiency_viaEmbeddingHom]

private lemma word_length (n : ℕ) (a : List ℕ) : (word n a).length = a.length + 1 := by
  simp [word]

private lemma mem_word_of_perm {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n))
    (x : Fin (n + 1)) : x ∈ word n a := by
  refine List.mem_map.mpr ⟨x.val, ?_, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  have hx : x.val ∈ List.range' 0 (n + 1) :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using x.isLt⟩
  exact (ha.cons 0).mem_iff.mpr hx

/- The anchored word has one orbit, even when `n = 0` and the orbit is a singleton. -/
private theorem word_formPerm_isFullCycle {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n)) :
    (word n a).formPerm.IsCycleOn _root_.Set.univ :=
  ⟨(word n a).formPerm.bijective.bijOn_univ, fun x _ y _ =>
    formPerm_sameCycle_of_mem (word_nodup ha) (mem_word_of_perm ha x) (mem_word_of_perm ha y)⟩

/- The word's modulo map does not change any of the in-range letters. -/
private lemma word_map_val {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n)) :
    (word n a).map Fin.val = 0 :: a := by
  simp only [word, List.map_map]
  calc
    _ = (0 :: a).map id := List.map_congr_left fun x hx => Nat.mod_eq_of_lt (word_bound ha hx)
    _ = _ := List.map_id _

private lemma word_getElem_eq_pow_zero {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n))
    (i : ℕ) (hi : i < (word n a).length) :
    (word n a)[i] = ((word n a).formPerm ^ i) 0 := by
  have h0 : (word n a)[0]'(by simp [word]) = 0 := rfl
  have hp := List.formPerm_pow_apply_getElem (word n a) (word_nodup ha) i 0
    (by simp [word])
  simpa only [h0, Nat.zero_add, Nat.mod_eq_of_lt hi] using hp.symm

/- A word's permutation determines the list by following the orbit from `0`. -/
private theorem word_formPerm_eq_iff {n : ℕ} {a b : List ℕ} (ha : a.Perm (List.range' 1 n))
    (hb : b.Perm (List.range' 1 n)) : (word n a).formPerm = (word n b).formPerm ↔ a = b := by
  constructor
  · intro h
    have hw : word n a = word n b := by
      apply List.ext_getElem
      · rw [word_length, word_length, (ha.trans hb.symm).length_eq]
      · intro i hi hj
        rw [word_getElem_eq_pow_zero ha i hi, word_getElem_eq_pow_zero hb i hj, h]
    exact (List.cons.inj (by
      simpa only [word_map_val ha, word_map_val hb] using congrArg (List.map Fin.val) hw)).2
  · rintro rfl
    rfl

/- The relative permutation is the identity exactly for the increasing list. -/
private theorem wordDeficiency_eq_zero_iff {n : ℕ} {a : List ℕ} (ha : a.Perm (List.range' 1 n)) :
    wordDeficiency n a = 0 ↔ a = List.range' 1 n := by
  rw [wordDeficiency, deficiency_eq_zero_iff, inv_mul_eq_one]
  exact (word_formPerm_eq_iff (List.Perm.refl _) ha).trans eq_comm

-- Exactly the five list pieces enumerated in the stock `.blockInterchange` neighbor function.
private def moveAt (x : List ℕ) (i j k l : ℕ) : List ℕ :=
  x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
    (x.drop i).take (j - i) ++ x.drop l

private lemma neighbors_blockInterchange_iff {x y : List ℕ} :
    y ∈ neighbors .blockInterchange x ↔
      ∃ i j k l : ℕ, i < j ∧ j ≤ k ∧ k < l ∧ l ≤ x.length ∧ y = moveAt x i j k l := by
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range, List.mem_range'_1,
    List.pure_def, ite_true, List.mem_singleton]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, l, hl, h⟩
    exact ⟨i,j,k,l,by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨i,j,k,l,hi,hj,hk,hl,h⟩
    exact ⟨i,by omega,j,by omega,k,by omega,l,by omega,h⟩

private lemma moveAt_perm (x : List ℕ) {i j k l : ℕ} (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ l) :
    (moveAt x i j k l).Perm x := by
  have h := exchange_pieces_perm (x.take i) (x.extract i j) (x.extract j k)
    (x.extract k l) (x.drop l)
  have hs : x.take i ++ x.extract i j ++ x.extract j k ++
      x.extract k l ++ x.drop l = x := by
    simp only [List.append_assoc, extract_append_drop x hk,
      extract_append_drop x hj, extract_append_drop x hi, List.take_append_drop]
  rw [hs] at h
  exact h

private lemma exchangedWord_cons {α : Type*} (z : α) (x : List α) (i j k l : ℕ) :
    exchangedWord (z :: x) i j k l =
      z :: (x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
        (x.drop i).take (j - i) ++ x.drop l) := by
  simp [exchangedWord, List.extract_eq_take_drop, List.drop_succ_cons, List.take_succ_cons]

private lemma exchangedWord_map {α β : Type*} (f : α → β) (w : List α) (i j k l : ℕ) :
    exchangedWord (w.map f) i j k l = (exchangedWord w i j k l).map f := by
  simp [exchangedWord, List.extract_eq_take_drop]

private lemma word_moveAt (n : ℕ) (x : List ℕ) (i j k l : ℕ) :
    word n (moveAt x i j k l) = exchangedWord (word n x) i j k l := by
  simp only [word, exchangedWord_map, exchangedWord_cons, moveAt]

private lemma word_moveAt_deficiency_lower (n : ℕ) (x : List ℕ) (hn : (word n x).Nodup)
    {i j k l : ℕ} (hij : i < j) (hjk : j ≤ k) (hkl : k < l) (hl : l ≤ x.length) :
    wordDeficiency n x ≤ wordDeficiency n (moveAt x i j k l) + 2 := by
  let w := word n x
  have hw : w.length = x.length + 1 := by simp [w, word]
  let a : Fin w.length := ⟨i, by omega⟩
  let b : Fin w.length := ⟨j, by omega⟩
  let c : Fin w.length := ⟨k, by omega⟩
  let d : Fin w.length := ⟨l, by omega⟩
  have hSwap := indexedExchange_formPerm w hn (a := a) (b := b) (c := c) (d := d)
    (show a < b from hij) (show b ≤ c from hjk) (show c < d from hkl)
  unfold wordDeficiency
  rw [word_moveAt, hSwap]
  simp only [← mul_assoc]
  let I := (word n (List.range' 1 n)).formPerm
  let S := w.formPerm
  let h := I⁻¹ * S
  let t := swap w[a.val] w[c.val]
  let u := swap w[b.val] w[d.val]
  change deficiency h ≤ deficiency (h * t * u) + 2
  have h₁ : deficiency h ≤ deficiency (h * t) + 1 := deficiency_right_swap_le _ _ _
  have h₂ : deficiency (h * t) ≤ deficiency (h * t * u) + 1 := deficiency_right_swap_le _ _ _
  omega

private lemma word_improving_neighbor (n : ℕ) (x : List ℕ) (hn : (word n x).Nodup)
    (hall : ∀ z : Fin (n + 1), z ∈ word n x)
    (hS : (word n x).formPerm.IsCycleOn _root_.Set.univ)
    (hI : (word n (List.range' 1 n)).formPerm.IsCycleOn _root_.Set.univ)
    (hne : (word n x).formPerm ≠ (word n (List.range' 1 n)).formPerm) :
    ∃ y ∈ neighbors .blockInterchange x,
      y.Perm x ∧ wordDeficiency n x = wordDeficiency n y + 2 := by
  let w := word n x
  have hw : w.length = x.length + 1 := by simp [w, word]
  obtain ⟨a, b, c, d, hab, hcd, hcross, hdiff, h⟩ := two_cuts_decrease hS hI hne
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (hall a)
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem (hall b)
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (hall c)
  obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem (hall d)
  have u : (⟨i,hi⟩ : Fin w.length) ≠ ⟨j,hj⟩ :=
    fun q => hab (congrArg (fun p : Fin w.length => w[p.val]) q)
  have v : (⟨k,hk⟩ : Fin w.length) ≠ ⟨l,hl⟩ :=
    fun q => hcd (congrArg (fun p : Fin w.length => w[p.val]) q)
  obtain ⟨a,b,c,d,hab,hbc,hcd,hperm⟩ := realize_pair_of_cuts hn u v hcross hdiff
  let y := moveAt x a b c d
  have hdl : d.val ≤ x.length := by
    exact Nat.le_of_lt_succ (d.isLt.trans_le hw.le)
  refine ⟨y, neighbors_blockInterchange_iff.mpr ⟨a, b, c, d, hab, hbc, hcd, hdl, rfl⟩,
    moveAt_perm x hab.le hbc hcd.le, ?_⟩
  unfold wordDeficiency
  rw [word_moveAt, hperm]
  exact h

private lemma within_blockInterchange_succ (x y : List ℕ) (t : ℕ) :
    within (.moves .blockInterchange) x y (t + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors .blockInterchange x,
        within (.moves .blockInterchange) z y t = true := by
  simp [within]

private lemma within_identity_iff_deficiency {n : ℕ} {x : List ℕ}
    (hx : x.Perm (List.range' 1 n)) (t : ℕ) :
    within (.moves .blockInterchange) x (List.range' 1 n) t = true ↔
      wordDeficiency n x ≤ 2 * t := by
  induction t generalizing x with
  | zero => simp [within, wordDeficiency_eq_zero_iff hx]
  | succ t ih =>
    rw [within_blockInterchange_succ]
    constructor
    · rintro (h | ⟨y, hy, hr⟩)
      · rw [(wordDeficiency_eq_zero_iff hx).2 h]
        omega
      · obtain ⟨i,j,k,l,hij,hjk,hkl,hl,rfl⟩ := neighbors_blockInterchange_iff.mp hy
        have hym := (moveAt_perm x hij.le hjk hkl.le).trans hx
        have hdist := (ih hym).1 hr
        have hmove := word_moveAt_deficiency_lower n x (word_nodup hx) hij hjk hkl hl
        omega
    · intro h
      by_cases hi : x = List.range' 1 n
      · exact Or.inl hi
      · have hne : (word n x).formPerm ≠ (word n (List.range' 1 n)).formPerm :=
          fun he => hi ((word_formPerm_eq_iff hx (List.Perm.refl _)).mp he)
        obtain ⟨y, hy, hp, he⟩ := word_improving_neighbor n x (word_nodup hx)
          (mem_word_of_perm hx) (word_formPerm_isFullCycle hx)
          (word_formPerm_isFullCycle (List.Perm.refl _)) hne
        exact Or.inr ⟨y,hy,(ih (hp.trans hx)).2 (by omega)⟩

private lemma even_wordDeficiency {n : ℕ} {x : List ℕ} (hx : x.Perm (List.range' 1 n)) :
    ∃ k : ℕ, wordDeficiency n x = 2 * k := by
  have step (b : ℕ) : ∀ z : List ℕ, z.Perm (List.range' 1 n) → wordDeficiency n z = b →
      ∃ k : ℕ, b = 2 * k := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro z hz hw
      by_cases he : z = List.range' 1 n
      · exact ⟨0, by simpa using hw.symm.trans ((wordDeficiency_eq_zero_iff hz).mpr he)⟩
      · have hne : (word n z).formPerm ≠ (word n (List.range' 1 n)).formPerm :=
          fun h => he ((word_formPerm_eq_iff hz (List.Perm.refl _)).mp h)
        obtain ⟨y, _, hy, hdrop⟩ := word_improving_neighbor n z (word_nodup hz)
          (mem_word_of_perm hz) (word_formPerm_isFullCycle hz)
          (word_formPerm_isFullCycle (List.Perm.refl _)) hne
        obtain ⟨k, hk⟩ := ih (wordDeficiency n y) (by omega) y (hy.trans hz) rfl
        exact ⟨k + 1, by omega⟩
  exact step _ _ hx rfl

/-- Block-interchange distance to the identity adds across a separated union. In
sublevel-set notation a budget is feasible precisely when it can be split between the
components. This does not require an optimal path to respect the separator at every step. -/
theorem blockUnion_toIdentity (a b : List ℕ)
    (ha : a.Perm (List.range' 1 a.length)) (hb : b.Perm (List.range' 1 b.length)) (t : ℕ) :
    within (.moves .blockInterchange) (separatedUnion a b)
        (List.range' 1 (a.length + b.length + 1)) t = true ↔
      ∃ u ≤ t, within (.moves .blockInterchange) a (List.range' 1 a.length) u = true ∧
        within (.moves .blockInterchange) b (List.range' 1 b.length) (t - u) = true := by
  have hUnion := separatedUnion_valid ha hb
  have hadd : wordDeficiency (a.length + b.length + 1) (separatedUnion a b) =
      wordDeficiency a.length a + wordDeficiency b.length b := deficiency_separatedUnion a b ha hb
  simp only [within_identity_iff_deficiency hUnion, within_identity_iff_deficiency ha,
    within_identity_iff_deficiency hb, hadd]
  obtain ⟨i, hi⟩ := even_wordDeficiency ha
  obtain ⟨j, hj⟩ := even_wordDeficiency hb
  rw [hi, hj]
  constructor
  · intro h
    exact ⟨i, by omega, le_rfl, by omega⟩
  · rintro ⟨u, hu, h₁, h₂⟩
    omega

end Cslib.Complexity.PermutationConsensus
