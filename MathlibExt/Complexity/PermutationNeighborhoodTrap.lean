/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! # Fixed-set traps in a union of independent permutations -/

@[expose] public section
namespace PermTrap

/-- **Permutations whose entire image of the source set stays inside a target.**
A permutation contributes one directed outgoing edge per vertex. Vertices are sampled
without replacement within a single permutation. Only the different permutations in a tuple
are independent; coincidences between them are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 12 and its hint, p. 134,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the containment event singled
out by the hint. -/
def trapped {A : Type*} [Fintype A] [DecidableEq A] (S T : Finset A) : Finset (Equiv.Perm A) :=
  Finset.univ.filter fun p => S.map p.toEmbedding ⊆ T

private theorem shift {A : Type*} [Finite A] (u v : Finset A) (h : u.card = v.card) :
    ∃ e : Equiv.Perm A, u.map e.toEmbedding=v := by
  classical
  let _ := Fintype.ofFinite A
  let p : A → Prop := (· ∈ u); let q : A → Prop := (· ∈ v)
  have eq : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by simpa [p,q] using h
  let f := Fintype.equivOfCardEq eq
  let g : {x // ¬p x} ≃ {x // ¬q x} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,eq])
  let e : Equiv.Perm A := Equiv.subtypeCongr f g
  refine ⟨e,Finset.eq_of_subset_of_card_le ?_ (by simpa using h.ge)⟩
  intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  have ev : e x=(f ⟨x,hx⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx]
  rw [show e.toEmbedding x=e x from rfl,ev]; exact (f ⟨x,hx⟩).property

/-- **The finite trapping probability is the binomial ratio raised to the number of draws.**
For a fixed source $S$ of size $s$, a target of size $t$ and $d$ independent uniform
permutations on $N$ labels, the probability of containment throughout is
$(\binom ts/\binom Ns)^d$. The identity below clears the denominators and counts ordered
tuples, including the empty tuple. It is zero for positive $d$ if $t<s$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7 exercises, Exercise 12 and its hint, p. 134,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for expansion with
high probability. Here the exact fixed-set count is established without taking a union bound
over possible traps. -/
theorem count {A : Type*} [Fintype A] [DecidableEq A] (S T : Finset A) (d : Nat) :
    Fintype.card (Fin d → (trapped S T : Type _)) * ((Fintype.card A).choose S.card)^d =
    (T.card.choose S.card)^d * (Nat.factorial (Fintype.card A))^d := by
  classical
  let img := fun p : Equiv.Perm A => S.map p.toEmbedding
  let fiber := fun u => Finset.univ.filter (fun p : Equiv.Perm A => img p=u)
  have equal (u : Finset A) (h : u.card=S.card) : (fiber u).card=(fiber S).card := by
    obtain ⟨e,sel⟩ := shift u S h
    have comp (p q : Equiv.Perm A) : img (p.trans q) = (img p).map q.toEmbedding := by
      unfold img; rw [Finset.map_map]; rfl
    have back : S.map e.symm.toEmbedding=u := by
      rw [←sel]; ext x; simp only [Finset.mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
    apply Finset.card_bij' (fun p _ => p.trans e) (fun p _ => p.trans e.symm)
    · intro p _; ext x; exact e.symm_apply_apply _
    · intro p _; ext x; exact e.apply_symm_apply _
    · intro p hp; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      have h : img p=u := (Finset.mem_filter.mp hp).2
      rw [comp,h,sel]
    · intro p hp; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      have h : img p=S := (Finset.mem_filter.mp hp).2
      rw [comp,h,back]
  have piece (U : Finset A) : (trapped S U).card = U.card.choose S.card*(fiber S).card := by
    have sum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Equiv.Perm A))
      (U.powersetCard S.card) img
    have rows := Finset.sum_const_nat (s := U.powersetCard S.card) (f := fun u => (fiber u).card)
      (m := (fiber S).card) (fun u hu => equal u (Finset.mem_powersetCard.mp hu).2)
    rw [Finset.card_powersetCard] at rows; rw [←rows]; convert sum.symm using 1
    simp [trapped,img,Finset.mem_powersetCard]
  have all : Nat.factorial (Fintype.card A) = (Fintype.card A).choose S.card*(fiber S).card := by
    simpa [trapped,Fintype.card_perm] using piece (Finset.univ : Finset A)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,piece,←mul_pow]; congr 1
  rw [all]; ring

end PermTrap
