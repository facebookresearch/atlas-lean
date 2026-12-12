/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-! # Upper-bounded automaton tolls and finite-horizon endpoint maxima -/

@[expose] public section
namespace TollCeiling
open Finset

/-- **A word accumulates a signed integer toll at each transition.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite-state runs. The signed tally is local. Defined here. -/
def bill {Q A : Type*} (d : Q → A → Q) (c : Q → A → Int) (q : Q) : List A → Int
  | [] => 0 | a::w => c q a+bill d c (d q a) w

private def visits {Q A : Type*} (d : Q → A → Q) (q : Q) : List A → List Q
  | [] => [q] | a::w => q::visits d (d q a) w

/-- **A reachable positive loop is the only obstruction to short maximum-toll witnesses.**
For a finite deterministic machine with a finite alphabet the signed totals from a
fixed start may be unbounded below. A common upper bound exists exactly when every
reachable return has nonpositive toll. Then each attainable endpoint maximizes its
toll on a word strictly shorter than the state count. Distinct words to the same
endpoint need not have the same cost, and strong connectivity is not required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic runs. The one-sided horizon and maxima are local. Proved here. -/
theorem horizon {Q A : Type*} [Fintype Q] [Finite A] (d : Q → A → Q) (c : Q → A → Int) (o : Q) :
    let bounded := ∃ B : Int,∀ w,bill d c o w≤B
    let noGain := ∀ p : Q,(∃ u : List A,u.foldl d o=p) → ∀ v : List A,v.foldl d p=p → bill d c p v≤0
    (bounded ↔ noGain) ∧ (noGain ↔ ∀ w : List A,∃ v : List A,v.length<Fintype.card Q ∧
      v.foldl d o=w.foldl d o ∧ bill d c o w≤bill d c o v) ∧ (noGain → ∀ w : List A,
      ∃ v : List A,v.length<Fintype.card Q ∧ v.foldl d o=w.foldl d o ∧
        ∀ u : List A,u.foldl d o=w.foldl d o → bill d c o u≤bill d c o v) := by
  classical
  let := Fintype.ofFinite A
  intro bounded noGain
  have join p w v : bill d c p (w++v)=bill d c p w+bill d c (w.foldl d p) v := by
    induction w generalizing p with | nil => simp [bill] | cons a w ih => simp [bill,ih,add_assoc]
  have pump (b : bounded) : noGain := by
    obtain ⟨B,bd⟩ := b; rintro p ⟨u,access⟩ v back; by_contra! pos
    have rep k : ∃ z : List A,z.foldl d p=p ∧ bill d c p z=(k:Nat)*bill d c p v := by
      induction k with
      | zero => exact ⟨[],rfl,by simp [bill]⟩
      | succ k ih =>
        obtain ⟨s,ret,cost⟩ := ih
        exact ⟨s++v,by rw [List.foldl_append,ret,back],by rw [join,ret,cost]; push_cast; ring⟩
    let C := B-bill d c o u; obtain ⟨s,_,e⟩ := rep (C.toNat+1)
    have le := bd (u++s); rw [join,access,e] at le
    have grow := mul_le_mul_of_nonneg_left (show (1:Int)≤bill d c p v by omega)
      (show (0:Int)≤((C.toNat+1:Nat):Int) by positivity)
    simp only [mul_one] at grow; push_cast at le grow; dsimp [C] at grow le; omega
  have cut p (w : List A) x (m : x ∈ visits d p w) : ∃ u v,w=u++v ∧ u.foldl d p=x ∧
      visits d x v <:+ visits d p w := by
    induction w generalizing p with
    | nil => have e : x=p := by simpa [visits] using m
             subst x; exact ⟨[],[],rfl,rfl,⟨[],rfl⟩⟩
    | cons a w ih => rcases List.mem_cons.mp m with rfl|inside
                     · exact ⟨[],_,rfl,rfl,⟨[],rfl⟩⟩
                     · obtain ⟨u,v,split,hit,suf⟩ := ih _ inside
                       exact ⟨a::u,v,by rw [split]; rfl,hit,suf.trans (List.suffix_cons ..)⟩
  have compress (safe : noGain) p (reach : ∃ u : List A,u.foldl d o=p) (w : List A) :
      ∃ v,(visits d p v).Nodup ∧ v.foldl d p=w.foldl d p ∧ bill d c p w≤bill d c p v := by
    induction w generalizing p with
    | nil => exact ⟨[],by simp [visits],rfl,le_rfl⟩
    | cons a w ih =>
      obtain ⟨u,hit⟩ := reach
      obtain ⟨v,nd,ve,le⟩ := ih (d p a) ⟨u++[a],by simp [List.foldl_append,hit]⟩
      by_cases m : p ∈ visits d (d p a) v
      · obtain ⟨b,z,split,back,suf⟩ := cut _ _ _ m; subst v
        have ng := safe p ⟨u,hit⟩ (a::b) back
        refine ⟨z,suf.sublist.nodup nd,?_,?_⟩
        · rw [List.foldl_append,back] at ve; exact ve
        · rw [join,back] at le; simp only [bill] at ng ⊢; omega
      · exact ⟨a::v,List.nodup_cons.mpr ⟨m,nd⟩,ve,by simp only [bill]; omega⟩
  have len p (w : List A) : (visits d p w).length=w.length+1 := by
    induction w generalizing p <;> simp_all [visits]
  let N := Fintype.card Q
  let C := (univ : Finset (Q × A)).sup (fun i => (c i.1 i.2).toNat)
  have cap p (w : List A) : bill d c p w≤(w.length: Int)*C := by
    induction w generalizing p with
    | nil => simp [bill]
    | cons a w ih =>
      have bound := le_sup (s:=univ) (f:=fun i : Q × A => (c i.1 i.2).toNat) (mem_univ (p,a))
      change (c p a).toNat≤C at bound; have h := ih (d p a)
      simp only [bill,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [show c p a≤(C:Int) by omega]
  let short := ∀ w : List A,∃ v : List A,
    v.length<N ∧ v.foldl d o=w.foldl d o ∧ bill d c o w≤bill d c o v
  have reduce (h : noGain) : short := by
    intro w; obtain ⟨v,nd,e,ge⟩ := compress h o ⟨[],rfl⟩ w; have l := nd.length_le_card
    rw [len] at l; exact ⟨v,l,e,ge⟩
  have bound (s : short) : bounded := by
    refine ⟨(N:Int)*C,?_⟩; intro w; obtain ⟨v,len',_,le⟩ := s w
    have lim : (v.length:Int) ≤ N := by exact_mod_cast len'.le
    exact le.trans ((cap o v).trans (mul_le_mul_of_nonneg_right lim (by positivity)))
  refine ⟨⟨pump,fun h => bound (reduce h)⟩,⟨reduce,fun s => pump (bound s)⟩,?_⟩
  intro h w; obtain ⟨B,bd⟩ := bound (reduce h)
  let D := fun k : Nat => ∃ v : List A,v.foldl d o=w.foldl d o ∧ (B-bill d c o v).toNat=k
  have ex : ∃ k,D k := ⟨_,w,rfl,rfl⟩; obtain ⟨v,ve,vm⟩ := Nat.find_spec ex
  obtain ⟨z,zl,ze,ge⟩ := reduce h v; refine ⟨z,zl,ze.trans ve,?_⟩; intro u ue
  have lo := Nat.find_min' ex (show D (B-bill d c o u).toNat from ⟨u,ue,rfl⟩)
  have one := bd u; have two := bd v; omega

end TollCeiling
