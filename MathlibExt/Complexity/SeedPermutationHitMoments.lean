/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Hit-count moments of a common seed permutation -/

@[expose] public section
namespace PermHits
open Finset

/-- **The hits of a seed permutation are the rows sent to a forbidden partner.**
Each seed has an arbitrary list of bad partners. One common bijection is used throughout.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes acceptance
depending on random choices. Defined here. -/
def hits {I : Type*} [Fintype I] [DecidableEq I] (bad : I → Finset I) (p : Equiv.Perm I) :=
  univ.filter (fun i => p i ∈ bad i)

/-- **A partial bad matching bijectively pairs selected rows and columns on forbidden cells.**
The forbidden columns can differ by row. Each partial assignment is counted once.
It does not specify where the remaining rows go.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the finite-choice
setting. Defined here. -/
noncomputable def placements {I : Type*} [Fintype I] [DecidableEq I] (bad : I → Finset I)
    (k : Nat) :=
  ∑ S ∈ (univ : Finset I).powersetCard k,
    ∑ T ∈ (univ : Finset I).powersetCard k,
    (univ.filter (fun p : S ≃ T => ∀ i : S,(p i).val ∈ bad i.val)).card

/-- **Partial matchings give exact binomial moments of the full permutation hit histogram.**
With $N$ seeds, marking $k$ hits in a full permutation gives a total of $r_k (N-k)!$,
where $r_k$ counts the partial bad matchings of size $k$. There are no such markings for
$k>N$. Grouping permutations by their exact hit count yields the same moment. Empty
seed sets and arbitrary overlapping lists of forbidden partners are included.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes computations whose
transitions are chosen by fair coin flips. Proved here. -/
theorem moment {I : Type*} [Fintype I] [DecidableEq I] (bad : I → Finset I) (k : Nat) :
    let N := Fintype.card I
    let H := fun j => (univ.filter (fun p : Equiv.Perm I => (hits bad p).card=j)).card
    (∑ p : Equiv.Perm I,(hits bad p).card.choose k)=placements bad k*(N-k).factorial ∧
    (∑ j ∈ range (N+1),H j*j.choose k)=placements bad k*(N-k).factorial := by
  classical
  intro N H
  have cell (S T : Finset I) (sc : S.card=k) (tc : T.card=k) :
      (univ.filter (fun p : Equiv.Perm I => S ⊆ hits bad p ∧ S.image p=T)).card=
      (univ.filter (fun e : S ≃ T => ∀ i : S,(e i).val ∈ bad i.val)).card*(N-k).factorial := by
    let V := univ.filter (fun p : Equiv.Perm I => S ⊆ hits bad p ∧ S.image p=T)
    let G := univ.filter (fun e : S ≃ T => ∀ i : S,(e i).val ∈ bad i.val)
    let C := {i : I // i ∉ S}; let D := {i : I // i ∉ T}
    have preserves (p : V) (i : I) : i ∈ S ↔ p.val i ∈ T := by
      rw [←(mem_filter.mp p.property).2.2]; constructor
      · exact mem_image_of_mem _
      · intro h; obtain ⟨j,jm,e⟩ := mem_image.mp h; exact p.val.injective e ▸ jm
    let f (p : V) : S ≃ T := p.val.subtypeEquiv (preserves p)
    let g (p : V) : C ≃ D := p.val.subtypeEquiv (p:=(fun i => i ∉ S)) (q:=(fun i => i ∉ T))
      (fun i => not_congr (preserves p i))
    let rebuild (e : S ≃ T) (c : C ≃ D) := Equiv.subtypeCongr e c
    have inS (e : S ≃ T) (c : C ≃ D) (i : S) : rebuild e c i.val=(e i).val := by
      simp [rebuild,Equiv.subtypeCongr,i.property]
    have outS (e : S ≃ T) (c : C ≃ D) (i : C) : rebuild e c i.val=(c i).val := by
      simp [rebuild,Equiv.subtypeCongr,i.property]
    have legal (e : G) (c : C ≃ D) : rebuild e.val c ∈ V := by
      apply mem_filter.mpr; refine ⟨mem_univ _,?_,?_⟩
      · intro i m; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
        rw [show rebuild e.val c i=(e.val ⟨i,m⟩).val from inS e.val c ⟨i,m⟩]
        exact (mem_filter.mp e.property).2 ⟨i,m⟩
      · ext i; constructor
        · rintro im; obtain ⟨j,jm,rfl⟩ := mem_image.mp im
          rw [show rebuild e.val c j=(e.val ⟨j,jm⟩).val from inS e.val c ⟨j,jm⟩]
          exact (e.val ⟨j,jm⟩).property
        · intro m; let j := e.val.symm ⟨i,m⟩; exact mem_image.mpr ⟨j.val,j.property,
            (inS _ _ j).trans (congrArg Subtype.val (e.val.apply_symm_apply _))⟩
    let eq : V ≃ G × (C ≃ D) := {
      toFun := fun p => (⟨f p,mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp
        ((mem_filter.mp p.property).2.1 i.property)).2⟩⟩,g p)
      invFun := fun p => ⟨rebuild p.1.val p.2,legal ..⟩
      left_inv := by intro p; apply Subtype.ext; apply Equiv.ext; intro i; by_cases m : i ∈ S
                     · exact inS _ _ ⟨i,m⟩
                     · exact outS _ _ ⟨i,m⟩
      right_inv := by rintro ⟨e,c⟩; apply Prod.ext
                      · apply Subtype.ext; apply Equiv.ext; intro i; exact Subtype.ext (inS _ _ i)
                      · apply Equiv.ext; intro i; exact Subtype.ext (outS _ _ i) }
    have cc : Fintype.card C=N-k := by simp [C,Fintype.card_subtype_compl,N,sc]
    have dc : Fintype.card D=N-k := by simp [D,Fintype.card_subtype_compl,N,tc]
    have iso : C ≃ D := Fintype.equivOfCardEq (cc.trans dc.symm)
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_equiv iso,cc] using
       Fintype.card_congr eq
  let sets := (univ : Finset I).powersetCard k
  have mark (p : Equiv.Perm I) :
      (hits bad p).card.choose k=(sets.filter (· ⊆ hits bad p)).card := by
    rw [←card_powersetCard]; congr 1; ext u; simp [sets]; tauto
  have partition (S : Finset I) (m : S ∈ sets) :
      (univ.filter (fun p : Equiv.Perm I => S ⊆ hits bad p)).card=
      ∑ T ∈ sets,(univ.filter (fun p : Equiv.Perm I => S ⊆ hits bad p ∧ S.image p=T)).card := by
    have e := sum_card_fiberwise_eq_card_filter
      (univ.filter (fun p : Equiv.Perm I => S ⊆ hits bad p))
      sets (fun p => S.image p)
    have yes (p : Equiv.Perm I) : S.image p ∈ sets := mem_powersetCard.mpr
      ⟨subset_univ _,(card_image_of_injective _ p.injective).trans (mem_powersetCard.mp m).2⟩
    simpa only [filter_true_of_mem (fun p _ => yes p),filter_filter] using e.symm
  have total : (∑ p : Equiv.Perm I,(hits bad p).card.choose k)=
      placements bad k*(N-k).factorial := by
    simp_rw [mark,card_filter]; rw [sum_comm]; unfold placements; rw [sum_mul]
    apply sum_congr rfl; intro S sm
    rw [sum_boole,Nat.cast_id,partition S sm,sum_mul]; apply sum_congr rfl; intro T tm
    exact cell S T (mem_powersetCard.mp sm).2 (mem_powersetCard.mp tm).2
  refine ⟨total,?_⟩; rw [←total]; dsimp only [H]; simp_rw [card_filter,sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro p _; have le := (hits bad p).card_le_univ
  simp [ite_mul,mem_range,show (hits bad p).card<N+1 by omega]

end PermHits
