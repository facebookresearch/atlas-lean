/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-! # Repeated factors and the longest-prefix spectrum of unordered position pairs -/

@[expose] public section
namespace FactorPairs
open Finset

/-- **A size-two position set agrees through level $k$ if its texts share a prefix of that length.**
No shorter suffix is padded. The empty prefix is shared by every pair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
prefixes and substrings. Defined here. -/
def Agrees {I A : Type*} (text : I → List A) (S : Finset I) (k : Nat) :=
  (∀ i ∈ S,k≤(text i).length) ∧ ∀ i ∈ S,∀ j ∈ S,(text i).take k=(text j).take k

/-- **The collision level counts common-prefix pairs by grouping positions with equal windows.**
Each full length-$k$ word contributes an unordered pair for every two distinct positions
where it starts. The input texts may be suffixes at the positions of a single host word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
prefixes of words. Defined here. -/
def level {I A : Type*} [DecidableEq A] (pos : Finset I) (text : I → List A) (k : Nat) :=
  let full := pos.filter (fun i => k≤(text i).length)
  ∑ w ∈ full.image (fun i => (text i).take k),
    ((full.filter (fun i => (text i).take k=w)).card).choose 2

/-- **Neighboring collision levels recover exact longest-prefix counts and their total length.**
Each pair is unordered and has two different indices. Equal suffix texts at different
indices can agree through their full length. The sum over positive levels equals the sum
of all pairwise longest-prefix lengths.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
prefixes and substrings. Proved here. -/
theorem spectrum {I A : Type*} [DecidableEq A] (pos : Finset I) (text : I → List A) :
    let P := pos.powersetCard 2
    let N := pos.sup (fun i => (text i).length)
    ∃ lcp : Finset I → Nat,(∀ S ∈ P,∀ k,k≤lcp S ↔ Agrees text S k) ∧
      (∀ k,level pos text k=(P.filter (fun S => k≤lcp S)).card) ∧
      (∀ k,level pos text k=(P.filter (fun S => lcp S=k)).card+level pos text (k+1)) ∧
      (∑ S ∈ P,lcp S)=∑ j ∈ range N,level pos text (j+1) := by
  classical
  intro P N
  have zero (S : Finset I) : Agrees text S 0 := by simp [Agrees]
  have down {S k h} (m : h≤k) (ok : Agrees text S k) : Agrees text S h := by
    refine ⟨fun i hi => m.trans (ok.1 i hi),?_⟩; intro i hi j hj
    simpa [List.take_take,Nat.min_eq_left m] using congrArg (List.take h) (ok.2 i hi j hj)
  let L (S) := Nat.findGreatest (Agrees text S) N
  have key {S} (s : S ∈ P) (k) : k≤L S ↔ Agrees text S k := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp s
    obtain ⟨i,si⟩ := card_pos.mp (show 0<S.card by omega)
    exact ⟨fun m => down m (Nat.findGreatest_spec (Nat.zero_le _) (zero S)),
      fun a => Nat.le_findGreatest
        ((a.1 i si).trans (le_sup (f:=fun i => (text i).length) (sub si))) a⟩
  have tail (k) : level pos text k=(P.filter (fun S => k≤L S)).card := by
    let F := pos.filter (fun i => k≤(text i).length)
    let W := F.image (fun i => (text i).take k)
    let B (w : List A) := (F.filter (fun i => (text i).take k=w)).powersetCard 2
    have cover : P.filter (fun S => k≤L S)=W.biUnion B := by
      ext S; simp only [mem_filter,mem_biUnion]; constructor
      · rintro ⟨s,m⟩; obtain ⟨sub,sz⟩ := mem_powersetCard.mp s
        obtain ⟨i,si⟩ := card_pos.mp (show 0<S.card by omega); have a := (key s k).1 m
        refine ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨sub si,a.1 i si⟩,rfl⟩,
          mem_powersetCard.mpr ⟨?_,sz⟩⟩
        intro j sj; exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub sj,a.1 j sj⟩,a.2 j sj i si⟩
      · rintro ⟨w,_,b⟩; obtain ⟨sub,sz⟩ := mem_powersetCard.mp b
        have row (i) (h : i ∈ S) := mem_filter.mp (sub h)
        have s : S ∈ P := mem_powersetCard.mpr ⟨fun i hi => (mem_filter.mp (row i hi).1).1,sz⟩
        exact ⟨s,(key s k).2 ⟨fun i hi => (mem_filter.mp (row i hi).1).2,
          fun i hi j hj => (row i hi).2.trans (row j hj).2.symm⟩⟩
    have dis : (↑W : Set (List A)).PairwiseDisjoint B := by
      intro u _ v _ ne; apply disjoint_left.mpr; intro S su sv
      obtain ⟨uS,sz⟩ := mem_powersetCard.mp su; obtain ⟨vS,_⟩ := mem_powersetCard.mp sv
      obtain ⟨i,h⟩ := card_pos.mp (show 0<S.card by omega)
      exact ne ((mem_filter.mp (uS h)).2.symm.trans (mem_filter.mp (vS h)).2)
    rw [cover,card_biUnion dis]; simp [level,F,W,B]
  refine ⟨L,fun _ m => key m,tail,?_,?_⟩
  · intro k; rw [tail,tail]; have split : P.filter (fun S => k≤L S)=
        P.filter (fun S => L S=k) ∪ P.filter (fun S => k+1≤L S) := by
          ext S; simp only [mem_union,mem_filter]; grind
    rw [split,card_union_of_disjoint]; apply disjoint_left.mpr
    intro S le eq; simp only [mem_filter] at le eq; omega
  · calc
      _ = ∑ S ∈ P,∑ j ∈ range N,if j<L S then 1 else 0 := by
        apply sum_congr rfl; intro S _; rw [sum_boole]; have lim : L S≤N := Nat.findGreatest_le N
        have eq : (range N).filter (fun j => j<L S)=range (L S) := by ext; simp; omega
        simp [eq]
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro j _; rw [tail,sum_boole]; rfl

end FactorPairs
