/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Paired landmark readings in a tree of positive edge lengths -/

@[expose] public section
namespace TreeRead
open Finset

/-- **The tree distance sums the lengths of the edge cuts separating two sites.**
The tree has finitely many edges. Deleting an edge gives two sides; the arbitrary naming of these
sides is immaterial.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives input queries. The
cut-distance observation is local. Defined here. -/
def dist {V E : Type*} [Fintype E] (side : E → V → Bool) (w : E → ℚ) (a b : V) :=
  ∑ e : E,if side e a=side e b then 0 else w e

/-- **The minimum separation of paired-distance codes is the least edge coverage by probe paths.**
On a finite tree with finitely many queries, a query subtracts the distances from the same source
to its two named landmarks.
Two sources have different answers precisely when their path and the probe path
share an edge. This uses compatibility of tree splits: two edge cuts cannot have
sites in all four intersections of their sides. Distinct sites are separated, and
each edge has adjacent endpoints differing at that cut only. A required number of
differing replies for *every* source pair is therefore equivalent to that many
landmark paths crossing every edge. No independence of the lengths is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies query models. The
paired-read separation criterion is local. Proved here. -/
theorem separation {V E J : Type*} [Fintype E] [Fintype J] (side : E → V → Bool) (w : E → ℚ)
    (pos : ∀ e, 0 < w e) (compatible : ∀ e f, ∃ u v, ∀ z, side e z ≠ u ∨ side f z ≠ v)
    (sep : ∀ x y : V,x≠y → ∃ e,side e x≠side e y)
    (endpts : ∀ e,∃ x y,∀ f,side f x≠side f y ↔ f=e) (a b : J → V) :
    let read := fun j x => dist side w x (a j)-dist side w x (b j)
    (∀ x y j,read j x≠read j y ↔ ∃ e,side e x≠side e y ∧ side e (a j)≠side e (b j)) ∧
      (∀ k : Nat,(∀ x y : V,x≠y → k≤(univ.filter (fun j => read j x≠read j y)).card) ↔
        ∀ e,k≤(univ.filter (fun j => side e (a j)≠side e (b j))).card) := by
  classical
  intro read
  have aligned {e f x y a b} (ex : side e x≠side e y) (ea : side e a≠side e b)
      (fx : side f x≠side f y) (fa : side f a≠side f b) :
      (side e x=side e a) ↔ (side f x=side f a) := by
    obtain ⟨u,v,no⟩ := compatible e f
    have X := no x; have Y := no y; have A := no a; have B := no b
    revert X Y A B ex ea fx fa
    generalize side e x=i; generalize side e y=j; generalize side e a=k; generalize side e b=l
    generalize side f x=i'; generalize side f y=j'; generalize side f a=k'; generalize side f b=l'
    clear no; decide +revert
  let val := fun e x a => if side e x=side e a then (0:ℚ) else w e
  have local' e x y a b : (val e x a-val e x b)-(val e y a-val e y b)=
      if side e x≠side e y ∧ side e a≠side e b then
        (if side e x=side e a then -(2*w e) else 2*w e) else 0 := by
    dsimp only [val]
    cases side e x <;> cases side e y <;> cases side e a <;> cases side e b <;> simp <;> ring
  have test x y j : read j x≠read j y ↔ ∃ e,side e x≠side e y ∧ side e (a j)≠side e (b j) := by
    let c := fun e => side e x≠side e y ∧ side e (a j)≠side e (b j)
    let T := univ.filter c
    have sum : read j x-read j y=∑ e ∈ T,(if side e x=side e (a j) then -(2*w e) else 2*w e) := by
      dsimp only [read,dist,T,c]; rw [sum_filter]
      simp_rw [←local' (x:=x) (y:=y)]; simp [val,sum_sub_distrib]
    constructor
    · intro ne; by_contra! none; have empty : T=∅ := by
        ext e; simp only [T,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        exact fun h => h.2 (none _ h.1)
      rw [empty,sum_empty] at sum; exact ne (sub_eq_zero.mp sum)
    · rintro ⟨e,ex,ea⟩; intro eq; rw [eq,sub_self] at sum
      have em : e ∈ T := mem_filter.mpr ⟨mem_univ _,ex,ea⟩
      have all f (m : f ∈ T) := aligned ex ea (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
      by_cases v : side e x=side e (a j)
      · have neg := sum_neg' (s:=T) (f:=fun f => if side f x=side f (a j) then -(2*w f) else 2*w f)
          (fun f m => by rw [ite_eq_left ((all f m).1 v)]; linarith [pos f])
          ⟨e,em,by rw [ite_eq_left v]; linarith [pos e]⟩; linarith
      · have plus := sum_pos' (s:=T) (f:=fun f => if side f x=side f (a j) then -(2*w f) else 2*w f)
          (fun f m => by rw [ite_eq_right (fun h => v ((all f m).2 h))]; linarith [pos f])
          ⟨e,em,by rw [ite_eq_right v]; linarith [pos e]⟩; linarith
  refine ⟨test,?_⟩; intro k; constructor
  · intro bound e; obtain ⟨x,y,h⟩ := endpts e; have xy := (h e).2 rfl
    apply (bound x y (fun eq => xy (congrArg _ eq))).trans; apply card_le_card; intro j m
    obtain ⟨f,fx,fa⟩ := (test ..).1 (mem_filter.mp m).2; rw [(h f).1 fx] at fa
    exact mem_filter.mpr ⟨mem_univ _,fa⟩
  · intro bound x y ne; obtain ⟨e,xy⟩ := sep _ _ ne; apply (bound e).trans; apply card_le_card
    intro j m; exact mem_filter.mpr ⟨mem_univ _,(test ..).2 ⟨e,xy,(mem_filter.mp m).2⟩⟩

end TreeRead
