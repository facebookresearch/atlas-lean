/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Inversion

import Mathlib.GroupTheory.SemidirectProduct

/-!
# Reduced words and inversion sequences

A Coxeter word is reduced exactly when its left (equivalently, right) inversion
sequence has no repeated reflection. The proof uses the parity of each
reflection's multiplicity, which is determined by the group element.

The parity argument is adapted from
`FormalizedPapers/GroupTheory/Petreolle2014/CyclicallyFullyCommutative/CylindricHeaps.lean`,
the formalization of Pétréolle's *Characterization of cyclically fully commutative
elements in finite and affine Coxeter groups* (arXiv:1403.1130).
-/

namespace CoxeterSystem

noncomputable section

open Function

open Classical in
private def parityPoint {X : Type*} (x : X) : Multiplicative (X → ZMod 2) :=
  Multiplicative.ofAdd (fun y => if y = x then 1 else 0)

private lemma parity_mul_self {X : Type*} (v : Multiplicative (X → ZMod 2)) : v * v = 1 := by
  apply Multiplicative.toAdd.injective
  funext x
  change v.toAdd x + v.toAdd x = 0
  exact CharTwo.add_self_eq_zero _

private def parityConj {G : Type*} [Group G] : G →* MulAut (Multiplicative (G → ZMod 2)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd (g⁻¹ * x * g))
      invFun := fun v => Multiplicative.ofAdd (fun x => v.toAdd (g * x * g⁻¹))
      left_inv := by intro v; apply Multiplicative.toAdd.injective; funext x; simp [mul_assoc]
      right_inv := by intro v; apply Multiplicative.toAdd.injective; funext x; simp [mul_assoc]
      map_mul' := by intro v w; rfl }
  map_one' := by
    ext v x
    simp
  map_mul' := by
    intro g h
    ext v x
    simp [mul_assoc]

private lemma parityConj_point {G : Type*} [Group G] (g x : G) :
    parityConj g (parityPoint x) = parityPoint (g * x * g⁻¹) := by
  classical
  apply Multiplicative.toAdd.injective
  funext y
  change (if g⁻¹ * y * g = x then (1 : ZMod 2) else 0) =
    if y = g * x * g⁻¹ then 1 else 0
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (fun z => g * z * g⁻¹) h
    simpa [mul_assoc] using this
  · intro h
    rw [h]
    simp [mul_assoc]

private def liftedSimple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    Multiplicative (W → ZMod 2) ⋊[parityConj] W :=
  ⟨parityPoint (cs.simple i), cs.simple i⟩

private def liftedWord {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    Multiplicative (W → ZMod 2) ⋊[parityConj] W :=
  (v.map (liftedSimple cs)).prod

private lemma liftedWord_right {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    (liftedWord cs v).right = cs.wordProd v := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change (liftedSimple cs i * liftedWord cs v).right = _
    rw [SemidirectProduct.mul_right, ih, cs.wordProd_cons]
    rfl

private lemma liftedWord_left {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    (liftedWord cs v).left = ((cs.leftInvSeq v).map parityPoint).prod := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change (liftedSimple cs i * liftedWord cs v).left = _
    rw [SemidirectProduct.mul_left, ih]
    simp only [CoxeterSystem.leftInvSeq, List.map_cons, List.prod_cons, List.map_map]
    congr 1
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, parityConj_point, MulAut.conj_apply, liftedSimple]

private lemma leftInvSeq_even {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) (m : ℕ) :
    cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * m)) =
      (List.range (2 * m)).map (fun k => (cs.simple i * cs.simple j) ^ k * cs.simple i) := by
  classical
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    have hk : k < 2 * m := by simpa using h₁
    rw [cs.getElem_leftInvSeq_alternatingWord i j m k hk]
    simp only [List.getElem_map, List.getElem_range]
    rw [cs.prod_alternatingWord_eq_mul_pow]
    have ho : ¬Even (2 * k + 1) := by simp
    rw [ite_eq_right ho]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    exact (mul_pow_mul (cs.simple i) (cs.simple j) k).symm

private lemma liftedWord_even {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) (m : ℕ) :
    liftedWord cs (CoxeterSystem.alternatingWord i j (2 * m)) =
      (liftedSimple cs i * liftedSimple cs j) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h, CoxeterSystem.alternatingWord, CoxeterSystem.alternatingWord]
    simp only [liftedWord, List.concat_eq_append, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, pow_succ, mul_assoc]

private lemma liftedSimple_relations {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : M.IsLiftable (liftedSimple cs) := by
  intro i j
  rw [← liftedWord_even]
  apply SemidirectProduct.ext
  · rw [liftedWord_left, leftInvSeq_even]
    have he : 2 * M i j = M i j + M i j := by omega
    rw [he, List.range_add]
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def,
      pow_add, cs.simple_mul_simple_pow, one_mul]
    exact parity_mul_self _
  · rw [liftedWord_right, cs.prod_alternatingWord_eq_mul_pow]
    simp

private def inversionLift {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Multiplicative (W → ZMod 2) ⋊[parityConj] W :=
  cs.lift ⟨liftedSimple cs, liftedSimple_relations cs⟩

private lemma inversionLift_word {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    inversionLift cs (cs.wordProd v) = liftedWord cs v := by
  induction v with
  | nil => simp [liftedWord]
  | cons i v ih =>
    rw [cs.wordProd_cons, map_mul, ih]
    change cs.lift ⟨liftedSimple cs, liftedSimple_relations cs⟩ (cs.simple i) *
      liftedWord cs v = _
    rw [cs.lift_apply_simple]
    rfl

open Classical in
private lemma parity_list_nodup {X : Type*} (l : List X) (hl : l.Nodup) (x : X) :
    ((l.map parityPoint).prod).toAdd x = if x ∈ l then 1 else 0 := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    change (if x = a then (1 : ZMod 2) else 0) + ((l.map parityPoint).prod).toAdd x = _
    rw [ih hl]
    by_cases hx : x = a
    · subst x
      simp [ha]
    · simp [hx]

open Classical in
private lemma parity_nodup_length_eq {X : Type*} {l r : List X} (hl : l.Nodup) (hr : r.Nodup)
    (h : (l.map parityPoint).prod = (r.map parityPoint).prod) : l.length = r.length := by
  classical
  have hmem : ∀ x, x ∈ l ↔ x ∈ r := by
    intro x
    have hx := congrArg (fun p : Multiplicative (X → ZMod 2) => p.toAdd x) h
    rw [parity_list_nodup l hl x, parity_list_nodup r hr x] at hx
    by_cases h₁ : x ∈ l <;> by_cases h₂ : x ∈ r <;> simp_all
  have he : l.toFinset = r.toFinset := by ext x; simp only [List.mem_toFinset, hmem]
  rw [← List.toFinset_card_of_nodup hl, ← List.toFinset_card_of_nodup hr, he]

/-- A word is reduced if and only if its left inversion sequence has no repeated reflection. -/
public theorem isReduced_iff_nodup_leftInvSeq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    cs.IsReduced v ↔ (cs.leftInvSeq v).Nodup := by
  refine ⟨CoxeterSystem.IsReduced.nodup_leftInvSeq cs, ?_⟩
  intro hv
  obtain ⟨r, hr, he⟩ := cs.exists_isReduced (cs.wordProd v)
  have h : ((cs.leftInvSeq v).map parityPoint).prod =
      ((cs.leftInvSeq r).map parityPoint).prod := by
    rw [← liftedWord_left, ← liftedWord_left, ← inversionLift_word, ← inversionLift_word, he]
  have hlen := parity_nodup_length_eq hv (hr.nodup_leftInvSeq cs) h
  simp only [cs.length_leftInvSeq] at hlen
  unfold CoxeterSystem.IsReduced
  rw [he, hr.eq, hlen]

/-- A word is reduced if and only if its right inversion sequence has no repeated reflection. -/
public theorem isReduced_iff_nodup_rightInvSeq {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    cs.IsReduced v ↔ (cs.rightInvSeq v).Nodup := by
  simpa only [cs.isReduced_reverse_iff, cs.leftInvSeq_reverse, List.nodup_reverse] using
    cs.isReduced_iff_nodup_leftInvSeq v.reverse

end

end CoxeterSystem
