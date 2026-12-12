/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Extreme prefix cursors of shuffle witnesses -/

@[expose] public section
namespace WeaveOrder
open Finset

/-- **A valid cursor emits the observed letter from the selected stream at every tick.**
At time $t$ the first source has supplied $p(t)$ symbols and the second has supplied
the other $t-p(t)$. Values outside the observed horizon do not matter. Fixing the
final first-source count also fixes the second-source count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word indexing. The cursor certificate is local. Defined here. -/
def Fits {A : Type*} (x y z : Nat → A) (n m : Nat) (p : Nat → Nat) :=
  p 0=0 ∧ p n=m ∧ ∀ t<n,(p (t+1)=p t+1 ∧ z t=x (p t)) ∨ (p (t+1)=p t ∧ z t=y (t-p t))

/-- **Exact weaves of two streams are closed under upper and lower prefix envelopes.**
Each step of either envelope is a step of an original witness, with the same two
endpoint counts and thus the same emitted symbol. For any nonempty instance a least
and a greatest cursor realize all coordinate extrema simultaneously. They coincide
on the horizon exactly when every two matching witnesses do.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed letters. The extremal-history theorem is local. Proved here. -/
theorem envelopes {A : Type*} (x y z : Nat → A) (n m : Nat) :
    let F := Fits x y z n m
    (∀ p q,F p → F q → F (fun t => min (p t) (q t)) ∧ F (fun t => max (p t) (q t))) ∧
      ((∃ p,F p) → ∃ l u,F l ∧ F u ∧ (∀ p,F p → ∀ t ≤ n,l t ≤ p t ∧ p t ≤ u t) ∧
        ((∀ t ≤ n,l t=u t) ↔ ∀ p q,F p → F q → ∀ t ≤ n,p t=q t)) := by
  classical
  intro F
  have both p q (hp : F p) (hq : F q) :
      F (fun t => min (p t) (q t)) ∧ F (fun t => max (p t) (q t)) := by
    have step {t a b c d} (v : (b=a+1 ∧ z t=x a) ∨ (b=a ∧ z t=y (t-a)))
        (w : (d=c+1 ∧ z t=x c) ∨ (d=c ∧ z t=y (t-c))) :
        ((min b d=min a c+1 ∧ z t=x (min a c)) ∨ (min b d=min a c ∧ z t=y (t-min a c))) ∧
        ((max b d=max a c+1 ∧ z t=x (max a c)) ∨ (max b d=max a c ∧ z t=y (t-max a c))) := by
      rcases v with ⟨hb,h⟩|⟨hb,h⟩ <;> rcases w with ⟨hd,g⟩|⟨hd,g⟩ <;>
        rcases lt_trichotomy a c with ac|ac|ca <;> grind
    obtain ⟨p0,pn,ps⟩ := hp; obtain ⟨q0,qn,qs⟩ := hq
    exact ⟨⟨by simp [p0,q0],by simp [pn,qn],fun t lt => (step (ps t lt) (qs t lt)).1⟩,
      ⟨by simp [p0,q0],by simp [pn,qn],fun t lt => (step (ps t lt) (qs t lt)).2⟩⟩
  refine ⟨both,?_⟩; rintro ⟨p,hp⟩
  have bounded q (ok : F q) t (tn : t ≤ n) : q t ≤ t := by
    induction t with
    | zero => exact ok.1.le
    | succ t ih => have pre := ih (by omega); rcases ok.2.2 t (by omega) with ⟨e,_⟩|⟨e,_⟩ <;> omega
  let score := fun (q : Nat → Nat) => ∑ i ∈ range (n+1),q i
  let B := (range ((n+1)*n+1)).filter (fun s => ∃ q,F q ∧ score q=s)
  have mem q (ok : F q) : score q ∈ B := by
    apply mem_filter.mpr; refine ⟨mem_range.mpr ?_,q,ok,rfl⟩
    have le : score q ≤ ∑ _i ∈ range (n+1),n := sum_le_sum (fun i m =>
      (bounded q ok i (by have := mem_range.mp m; omega)).trans (by have := mem_range.mp m; omega))
    simpa using Nat.lt_succ_of_le le
  obtain ⟨l,hl,lo⟩ := (mem_filter.mp (min'_mem B ⟨_,mem p hp⟩)).2
  obtain ⟨u,hu,hi⟩ := (mem_filter.mp (max'_mem B ⟨_,mem p hp⟩)).2
  have bounds q (ok : F q) t (tn : t≤n) : l t≤q t ∧ q t≤u t := by
    have index : t ∈ range (n+1) := mem_range.mpr (by omega)
    constructor
    · by_contra! bad; have v := (both _ _ hl ok).1
      have drop : score (fun i => min (l i) (q i)) < score l :=
        sum_lt_sum (fun i _ => min_le_left ..) ⟨t,index,by omega⟩
      have le := min'_le _ _ (mem _ v); omega
    · by_contra! bad; have v := (both _ _ hu ok).2
      have rise : score u < score (fun i => max (u i) (q i)) :=
        sum_lt_sum (fun i _ => le_max_left ..) ⟨t,index,by omega⟩
      have le := le_max' _ _ (mem _ v); omega
  exact ⟨l,u,hl,hu,bounds,⟨fun eq a b ha hb t tn => by
    have := bounds a ha t tn; have := bounds b hb t tn; have := eq t tn; omega,
    fun eq => eq l u hl hu⟩⟩

end WeaveOrder
