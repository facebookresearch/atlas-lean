/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! # Extending a partial inventory of parse spans -/

@[expose] public section
namespace SpanDemand
open Finset

/-- **A parse inventory contains exactly the nonempty half-open spans of a full ordered tree.**
A terminal contributes one unit interval and a binary fork joins adjacent children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the binary parse shape. The inventory is local. Defined here. -/
inductive Layout : Nat → Nat → Finset (Nat × Nat) → Prop where
  | leaf (a) : Layout a (a+1) {(a,a+1)}
  | fork {a k b L R} : Layout a k L → Layout k b R → Layout a b (insert (a,b) (L ∪ R))

/-- **Two spans are compatible if disjoint, possibly touching, or one contains the other.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered leaf positions. Defined here. -/
def Compatible (p q : Nat × Nat) := p.2 ≤ q.1 ∨ q.2 ≤ p.1 ∨
  (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2)

private theorem bounds {a b T} (h : Layout a b T) : a < b ∧
    ∀ p ∈ T,a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
  induction h with
  | leaf a => simp
  | @fork a k b L R l r il ir =>
    refine ⟨by omega,?_⟩; intro p m; simp only [mem_insert,mem_union] at m
    rcases m with rfl|m|m
    · exact ⟨le_rfl,by omega,le_rfl⟩
    · have := il.2 p m; omega
    · have := ir.2 p m; omega

private theorem compatible {a b T} (h : Layout a b T) : ∀ p ∈ T,∀ q ∈ T,Compatible p q := by
  induction h with
  | leaf a => simp [Compatible]
  | @fork a k b L R l r il ir =>
    intro p pm q qm; have ak := (bounds l).1; have kb := (bounds r).1
    have bl := (bounds l).2; have br := (bounds r).2
    simp only [mem_insert,mem_union] at pm qm
    rcases pm with rfl|pm|pm <;> rcases qm with rfl|qm|qm <;> first
      | exact il _ pm _ qm | exact ir _ pm _ qm | dsimp [Compatible]; grind

/-- **Noncrossing demands are exactly the realizable families, with an explicit root split test.**
Assume the word is nonempty (`a < b`) and every requested span is nonempty and lies inside the
word (`a ≤ p.1 < p.2 ≤ b`). If two requests cross, no full parse contains both. Otherwise every
strict interior gap is an attainable root split precisely when no proper requested span
straddles it. The whole-word request does not constrain that split, and unit spans cost no
choice.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary parse shapes. The extension and split test are local. Proved here. -/
theorem extend (D : Finset (Nat × Nat)) {a b : Nat} (pos : a < b)
    (inside : ∀ p ∈ D, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) :
    let lam := ∀ p ∈ D,∀ q ∈ D,Compatible p q
    ((∃ T,Layout a b T ∧ D ⊆ T) ↔ lam) ∧
      ∀ k,a < k → k < b →
        ((∃ L R,Layout a k L ∧ Layout k b R ∧ D ⊆ insert (a,b) (L ∪ R)) ↔
          lam ∧ ∀ p ∈ D,p=(a,b) ∨ p.2 ≤ k ∨ k ≤ p.1) := by
  classical
  intro lam
  have combine (u k v) {L R} (l : Layout u k L) (r : Layout k v R)
      (left : ∀ p ∈ D,u ≤ p.1 → p.2 ≤ k → p ∈ L)
      (right : ∀ p ∈ D,k ≤ p.1 → p.2 ≤ v → p ∈ R)
      (splits : ∀ p ∈ D,u ≤ p.1 → p.2 ≤ v → p=(u,v) ∨ p.2 ≤ k ∨ k ≤ p.1) :
      ∀ p ∈ D,u ≤ p.1 → p.2 ≤ v → p ∈ insert (u,v) (L ∪ R) := by
    intro p pm lo hi; simp only [mem_insert,mem_union]; rcases splits p pm lo hi with eq|x|y
    · exact Or.inl eq
    · exact Or.inr (Or.inl (left p pm lo x))
    · exact Or.inr (Or.inr (right p pm y hi))
  have build (ok : lam) (n u v : Nat) (gap : v-u=n) (uv : u < v) : ∃ T,Layout u v T ∧
      ∀ p ∈ D,u ≤ p.1 → p.2 ≤ v → p ∈ T := by
    induction n using Nat.strong_induction_on generalizing u v with | ind n rec =>
      by_cases unit : u+1=v
      · subst v; refine ⟨_,.leaf u,?_⟩; intro p pm lo hi; have non := (inside p pm).2.1
        apply mem_singleton.mpr; exact Prod.ext (by omega) (by omega)
      let C := (Ico (u+1) v).filter (fun k => k=u+1 ∨ (u,k) ∈ D)
      have live : C.Nonempty := ⟨u+1,by simp [C]; omega⟩
      let k := C.max' live; have m := max'_mem C live
      obtain ⟨rangeK,anchor⟩ := mem_filter.mp m; obtain ⟨low,high⟩ := mem_Ico.mp rangeK
      change u+1 ≤ k at low; change k < v at high
      obtain ⟨L,l,lm⟩ := rec (k-u) (by omega) u k rfl (by omega)
      obtain ⟨R,r,rm⟩ := rec (v-k) (by omega) k v rfl high
      refine ⟨_,.fork l r,combine _ _ _ l r lm rm ?_⟩; intro p pm lo hi
      by_contra! bad; obtain ⟨ne,after,before⟩ := bad
      have start : p.1=u := by
        rcases anchor with eq|req
        · change k=u+1 at eq; omega
        · have c := ok (u,k) req p pm; dsimp [Compatible] at c; omega
      have short : p.2 < v := by by_contra! h; exact ne (Prod.ext start (by omega))
      have pm' : (u,p.2) ∈ D := by simpa [←start] using pm
      have cm : p.2 ∈ C := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,short⟩,Or.inr pm'⟩
      have max' : p.2 ≤ k := le_max' C _ cm; omega
  have necessity {u v T} (h : Layout u v T) (hD : D ⊆ T) : lam :=
    fun p pm q qm => compatible h p (hD pm) q (hD qm)
  refine ⟨⟨fun ⟨_,h,sub⟩ => necessity h sub,?_⟩,?_⟩
  · intro ok; obtain ⟨T,h,m⟩ := build ok _ a b rfl pos
    exact ⟨T,h,fun p pm => m p pm (inside p pm).1 (inside p pm).2.2⟩
  · intro k lo hi; constructor
    · rintro ⟨L,R,l,r,D'⟩; refine ⟨necessity (.fork l r) D',?_⟩; intro p pm
      have m := D' pm; simp only [mem_insert,mem_union] at m; rcases m with e|m|m
      · exact Or.inl e
      · exact Or.inr (Or.inl ((bounds l).2 p m).2.2)
      · exact Or.inr (Or.inr ((bounds r).2 p m).1)
    · rintro ⟨ok,cut⟩; obtain ⟨L,l,lm⟩ := build ok _ a k rfl lo
      obtain ⟨R,r,rm⟩ := build ok _ k b rfl hi
      exact ⟨L,R,l,r,fun p m => combine _ _ _ l r lm rm (fun p m _ _ => cut p m) p m
        (inside p m).1 (inside p m).2.2⟩

end SpanDemand
