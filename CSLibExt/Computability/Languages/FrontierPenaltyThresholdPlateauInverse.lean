/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Inverting a frontier pruning path through its tied price levels -/

@[expose] public section
namespace PrunePrice
open Finset

/-- **A partial expansion contains every prerequisite of every expanded fork.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The prerequisite convention is local. Defined here. -/
def closed {I : Type*} (before : I → I → Prop) (S : Finset I) := ∀ j ∈ S,∀ i,before i j → i ∈ S

/-- **Tie-level balances characterize an entire price path and bound all optimal frontiers.**
Give the forks a finite prerequisite relation, a signed rational gain and a
proposed rational cutoff. A prerequisite has cutoff at least its dependent's.
At a common price each expansion earns gain minus price. Both the strictly
above-price and the at-least-price expansion sets optimize at every price exactly
under these local tests: on each equal-cutoff layer the total gain equals the
cutoff times the layer size, and no relatively closed subset has positive excess.
Then every optimal expansion set contains the strict set and lies inside the
weak one. In particular these two canonical price paths cannot be imitated by
a different cutoff at any named fork with the same gains.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
parse trees. The inverse gain constraints and optimal-frontier bounds are local. Proved here. -/
theorem plateaus {I : Type*} [Fintype I] (E : I → I → Prop) (g b : I → ℚ)
    (order : ∀ i j, E i j → b j ≤ b i) :
    let high := fun t => univ.filter (fun i => t < b i)
    let weak := fun t => univ.filter (fun i => t≤b i)
    let layer := fun t => univ.filter (fun i => b i=t)
    let fee := fun (S : Finset I) t => ∑ i ∈ S,(g i-t)
    let best := fun S t => closed E S ∧ ∀ V,closed E V → fee V t≤fee S t
    let path := ∀ t,best (high t) t ∧ best (weak t) t
    let test := ∀ t,fee (layer t) t=0 ∧ ∀ D ⊆ layer t,
      (∀ j ∈ D,∀ i ∈ layer t,E i j → i ∈ D) → fee D t≤0
    (path ↔ test) ∧ (path → ∀ t S,best S t → high t ⊆ S ∧ S ⊆ weak t) := by
  classical
  intro high weak layer fee best path test
  have H t : closed E (high t) := fun j m i e =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp m).2 (order i j e)⟩
  have W t : closed E (weak t) := fun j m i e =>
    mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp m).2 (order i j e)⟩
  have dis t : Disjoint (high t) (layer t) := by
    apply disjoint_left.mpr; intro i h l; simp_all [high,layer]
  have union t : high t ∪ layer t=weak t := by
    ext i; simp only [high,layer,weak,mem_union,mem_filter,mem_univ,true_and]; grind
  have add (S D : Finset I) t (sd : Disjoint S D) : fee (S ∪ D) t=fee S t+fee D t := sum_union sd
  have necessary (p : path) : test := by
    intro t; obtain ⟨hi,wi⟩ := p t; have le := hi.2 _ wi.1; have ge := wi.2 _ hi.1
    rw [←union,add _ _ _ (dis t)] at le ge; refine ⟨by linarith,?_⟩
    intro D sub rel
    have ok : closed E (high t ∪ D) := by
      intro j m i ij; rcases mem_union.mp m with h|d
      · exact mem_union_left _ (H _ _ h _ ij)
      · have atJ : b j=t := (mem_filter.mp (sub d)).2; have l := order i j ij
        by_cases e : b i=t
        · exact mem_union_right _ (rel _ d _ (mem_filter.mpr ⟨mem_univ _,e⟩) ij)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (atJ ▸ l) (Ne.symm e)⟩)
    have z := hi.2 _ ok; rw [add _ _ _ ((dis t).mono_right sub)] at z; linarith
  let res := fun S : Finset I => ∑ i ∈ S,(g i-b i)
  let mid := fun (S : Finset I) t => ∑ i ∈ S,(b i-t)
  have decomp S t : fee S t=res S+mid S t := by
    dsimp only [fee,res,mid]; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  let levels := univ.image b
  have byLevel S : res S=∑ z ∈ levels,fee (S.filter (fun i => b i=z)) z := by
    dsimp only [res]
    rw [←sum_fiberwise_of_maps_to (t:=levels) (g:=b)
      (fun i (_ : i ∈ S) => mem_image_of_mem _ (mem_univ i))
      (fun i => g i-b i)]; apply sum_congr rfl; intro z _; apply sum_congr rfl; intro i m
    rw [(mem_filter.mp m).2]
  have resBound (testOK : test) S (ok : closed E S) : res S≤0 := by
    rw [byLevel]; apply sum_nonpos; intro z _; apply (testOK z).2
    · intro i m; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    · intro j m i inside ij
      exact mem_filter.mpr ⟨ok j (mem_filter.mp m).1 i ij,(mem_filter.mp inside).2⟩
  have saturated (testOK : test) (pred : ℚ → Prop) [DecidablePred pred] :
      res (univ.filter (fun i => pred (b i)))=0 := by
    rw [byLevel]; apply sum_eq_zero; intro z _; by_cases hz : pred z
    · have eq : (univ.filter (fun i => pred (b i))).filter (fun i => b i=z)=layer z := by
        ext i; simp [layer]; grind
      rw [eq]; exact (testOK z).1
    · have eq : (univ.filter (fun i => pred (b i))).filter (fun i => b i=z)=∅ := by ext; simp; grind
      simp [eq,fee]
  have gap S t : mid S t≤mid (high t) t ∧
      (mid S t=mid (high t) t ↔ high t ⊆ S ∧ S ⊆ weak t) := by
    let f := fun i : I => if i ∈ S then b i-t else 0
    let h := fun i : I => if t < b i then b i-t else 0
    have fh i : f i≤h i := by dsimp [f,h]; split_ifs <;> linarith
    have sf : mid S t=∑ i,f i := by dsimp [mid,f]; rw [←sum_filter]; simp
    have sh : mid (high t) t=∑ i,h i := sum_filter ..
    rw [sf,sh]; refine ⟨sum_le_sum (fun i _ => fh i),?_⟩
    have equal : (∑ i,f i)=∑ i,h i ↔ ∀ i,f i=h i := by
      constructor
      · intro e i; by_contra ne; exact (ne_of_lt (sum_lt_sum (fun i _ => fh i)
            ⟨i,mem_univ _,lt_of_le_of_ne (fh i) ne⟩)) e
      · intro e; simp_rw [e]
    rw [equal]; constructor
    · intro eq; constructor <;> intro i m
      · by_contra ni; have lt := (mem_filter.mp m).2; have e := eq i
        simp [f,h,ni,lt] at e; linarith
      · apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; by_contra! lt
        have e := eq i; simp [f,h,m,not_lt.mpr lt.le] at e; linarith
    · rintro ⟨a,c⟩ i; by_cases m : i ∈ S
      · have weak' : t≤b i := (mem_filter.mp (c m)).2
        by_cases lt : t < b i <;> simp [f,h,m,lt]; linarith
      · have nh : ¬t < b i := fun lt => m (a (mem_filter.mpr ⟨mem_univ _,lt⟩)); simp [f,h,m,nh]
  have maxed (testOK : test) t S (ok : closed E S) : fee S t≤mid (high t) t := by
    rw [decomp]; linarith [(gap S t).1,resBound testOK S ok]
  have canon (testOK : test) t : fee (high t) t=mid (high t) t ∧ fee (weak t) t=mid (high t) t := by
    have a := saturated testOK (fun z => t < z); have c := saturated testOK (fun z => t≤z)
    have sub : high t ⊆ weak t := fun i m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.le⟩
    rw [decomp,decomp,a,c,zero_add,zero_add]; exact ⟨rfl,(gap _ _).2.2 ⟨sub,Subset.rfl⟩⟩
  refine ⟨⟨necessary,?_⟩,?_⟩
  · intro ok t; obtain ⟨h,w⟩ := canon ok t
    exact ⟨⟨H t,fun S c => h ▸ maxed ok t S c⟩,⟨W t,fun S c => w ▸ maxed ok t S c⟩⟩
  · intro p t S h; have ok := necessary p; have eq := (canon ok t).1; have bnd := h.2 _ (H t)
    rw [eq,decomp] at bnd; apply (gap S t).2.1; linarith [(gap S t).1,resBound ok S h.1]

end PrunePrice
