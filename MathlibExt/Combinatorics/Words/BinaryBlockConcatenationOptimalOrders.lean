/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # All maximizing orders for concatenation of binary blocks -/

@[expose] public section
namespace JoinKey

/-- **Normalize a binary concatenation as a fraction, with an optional continuation.**
The scale of a block of positive width $w$ is $2^w$. Its value includes all leading
zeros at that fixed width. Evaluating a complete concatenation uses continuation
zero. Permutations have equal total width, so maximizing this score also maximizes
the unsigned integer value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
concatenation. The normalized block evaluation is local. Defined here. -/
def score {I : Type*} (d v : I → ℚ) : List I → ℚ → ℚ
  | [],t => t | a::l,t => (v a+score d v l t)/d a

/-- **The complete optimizer set sorts blocks by their infinite-repeat binary values.**
For each named block divide its integer value by its scale minus one. Exactly the
orders nonincreasing in this key maximize the concatenation, ties in any order.
The statement allows any rational scales above one and any signed block values;
nothing requires the distinct blocks or their keys to be different.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered word concatenation. The sharp ordering criterion is local. Proved here. -/
theorem optimum {I : Type*} (d v : I → ℚ) (large : ∀ i, 1 < d i) (w : List I) :
    let f := score d v
    let key := fun i => v i/(d i-1)
    ( (∀ l,l.Perm w → f l 0≤f w 0) ↔ w.Pairwise (fun a b => key b≤key a) ) ∧
      ∃ l,l.Perm w ∧ ∀ z,z.Perm w → f z 0≤f l 0 := by
  classical
  intro f key
  have pos a : 0<d a := lt_trans zero_lt_one (large a)
  have local' a b l : f (a::b::l) 0≤f (b::a::l) 0 ↔ key a≤key b := by
    change (v a+(v b+f l 0)/d b)/d a≤(v b+(v a+f l 0)/d a)/d b ↔ _
    rw [div_le_div_iff₀ (pos a) (pos b)]; dsimp [key]
    rw [div_le_div_iff₀ (sub_pos.mpr (large a)) (sub_pos.mpr (large b))]
    simp only [add_mul,div_mul_cancel₀ _ (pos a).ne',div_mul_cancel₀ _ (pos b).ne']
    constructor <;> intro h <;> linarith
  have cons a l r : f (a::l) 0≤f (a::r) 0 ↔ f l 0≤f r 0 := by
    change (_+_)/d a≤(_+_)/d a ↔ _; rw [div_le_div_iff_of_pos_right (pos a),add_le_add_iff_left]
  have front a l r (ok : ∀ i ∈ l,key i≤key a) : f (l++a::r) 0≤f (a::(l++r)) 0 := by
    induction l with
    | nil => exact le_rfl
    | cons b l ih =>
      have v1 := ih (fun i m => ok i (by simp [m])); have v2 := (cons b ..).2 v1
      exact v2.trans ((local' b a _).2 (ok b (by simp)))
  have order l : (∀ z,z.Perm l → f z 0≤f l 0) ↔ l.Pairwise (fun a b => key b≤key a) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      constructor
      · intro best; have tail := ih.1 (fun z zp => (cons a ..).1 (best (a::z) (zp.cons a)))
        cases l with
        | nil => simp
        | cons b r =>
          have first := (local' b a _).1 (best (b::a::r) (List.Perm.swap ..))
          rw [List.pairwise_cons] at tail ⊢; refine ⟨?_,List.pairwise_cons.mpr tail⟩
          intro i m; rcases List.mem_cons.mp m with rfl|m
          · exact first
          · exact (tail.1 i m).trans first
      · intro good z perm; obtain ⟨ok,tail⟩ := List.pairwise_cons.mp good
        obtain ⟨l',r,rfl⟩ := List.append_of_mem (perm.mem_iff.mpr (List.mem_cons_self : a ∈ a::l))
        have p : (l'++r).Perm l := List.Perm.cons_inv ((List.perm_middle.symm).trans perm)
        have move := front a l' r (fun i m => ok i (p.mem_iff.mp (List.mem_append_left _ m)))
        exact move.trans ((cons a ..).2 (ih.2 tail _ p))
  refine ⟨order w,?_⟩
  let cmp := fun a b => decide (key b≤key a)
  have sorted := List.pairwise_mergeSort (le:=cmp) (by
    intro a b c ab bc; simp only [cmp,decide_eq_true_eq] at *; exact bc.trans ab)
    (by intro a b; simpa [cmp] using le_total (key b) (key a)) w
  let l := w.mergeSort cmp; have eq : l.Perm w := List.mergeSort_perm ..
  exact ⟨l,eq,fun z perm => (order l).2 (by simpa [l,cmp] using sorted) z (perm.trans eq.symm)⟩

/-- **Deleting each named occurrence once recovers every block value in a known order.**
The widths (or rational scales greater than one) and order are known, the values
are not. Read only the concatenations omitting one occurrence at a time, with no
reading for the original list. Two or more blocks suffice, including ties or
repeated names. For an optimal order each retained subsequence is still sorted
by its original keys. With one block its only deletion is empty for every value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
words and concatenation. The omitted-block inverse is local. Proved here. -/
theorem omissions {I : Type*} (d v u : I → ℚ) (large : ∀ i, 1 < d i) (w : List I)
    (two : 2 ≤ w.length) :
    (∀ l i r,w=l++i::r → score d v (l++r) 0=score d u (l++r) 0) ↔ ∀ i ∈ w,v i=u i := by
  have pos i : 0<d i := lt_trans zero_lt_one (large i)
  have update (f : I → ℚ) l a r : score d f (l++[a]) 0=score d f (l++a::r) 0+
      (score d f l 0-score d f (l++r) 0)/d a := by
    induction l with
    | nil => simp only [List.nil_append,score]; ring
    | cons b l ih => simp only [List.cons_append,score]; rw [ih]; ring
  have eqTail i l f g (h : score d f (l++[i]) 0-score d f l 0=score d g (l++[i]) 0-score d g l 0) :
      f i=g i := by
    induction l with
    | nil => simp only [List.nil_append,score,add_zero,sub_zero] at h
             exact (div_left_inj₀ (pos i).ne').mp h
    | cons a l ih => simp only [List.cons_append,score,←sub_div,add_sub_add_left_eq_sub] at h
                     exact ih ((div_left_inj₀ (pos a).ne').mp h)
  constructor
  · intro obs
    let D := fun l => score d v l 0-score d u l 0
    have diff l a r (eq : w=l++a::r) : D (l++[a])=D w+D l/d a := by
      have atV := update v l a r; have atU := update u l a r; rw [obs l a r eq] at atV
      dsimp only [D]; rw [atV,atU,eq]; ring
    have pref l r (eq : w=l++r) : ∃ c : ℚ,0≤c ∧ (l≠[] → 0<c) ∧ D l=c*D w := by
      induction l using List.reverseRecOn generalizing r with
      | nil => exact ⟨0,le_rfl,by simp,by simp [D,score]⟩
      | append_singleton l i ih =>
        have split : w=l++i::r := by simpa using eq
        obtain ⟨c,nn,_,e⟩ := ih (i::r) split
        have pp : 0<1+c/d i := by have := div_nonneg nn (pos i).le; linarith
        exact ⟨_,pp.le,fun _ => pp,by rw [diff _ _ _ split,e]; ring⟩
    obtain ⟨l,a,eq⟩ : ∃ l a,w=l++[a] := by
      have ne : w≠[] := by intro e; simp [e] at two
      exact ⟨w.dropLast,w.getLast ne,(List.dropLast_append_getLast ne).symm⟩
    have notnil : l≠[] := by intro e; simp [eq,e] at two
    have zero : D l=0 := by dsimp [D]; apply sub_eq_zero.mpr; simpa using obs l a [] eq
    obtain ⟨c,_,cp,rel⟩ := pref l [a] eq; rw [zero] at rel
    have allZero : D w=0 := (mul_eq_zero.mp rel.symm).resolve_left (cp notnil).ne'
    intro i im; obtain ⟨p,t,split⟩ := List.append_of_mem im
    obtain ⟨_,_,_,pe⟩ := pref p (i::t) split; rw [allZero,mul_zero] at pe
    have e := diff _ _ _ split; rw [allZero,pe,zero_div,add_zero] at e
    dsimp only [D] at e pe; apply eqTail i p v u; linarith
  · intro h l i r eq; have aux z (ok : ∀ a ∈ z,v a=u a) : score d v z 0=score d u z 0 := by
      induction z with
      | nil => rfl
      | cons a z ih => simp only [score,ok a (by simp),ih (fun b m => ok b (by simp [m]))]
    apply aux; intro a am; apply h; rw [eq]; simpa only [List.mem_append,List.mem_cons] using
      (show a ∈ l ∨ a=i ∨ a ∈ r from (List.mem_append.mp am).imp_right Or.inr)

end JoinKey
