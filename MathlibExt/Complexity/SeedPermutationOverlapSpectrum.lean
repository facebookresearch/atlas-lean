/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! # Overlap spectrum under permutation of a shared random tape -/

@[expose] public section
namespace SeedRelabel
open Finset

/-- **The relabelled successes are the tickets on which the second verdict becomes true.**
A permutation of a finite uniform pool preserves that test's marginal success count.
The first test's success set is unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative deterministic random-tape model, p. 117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies randomized verdicts
on deterministic tape inputs. Defined here. -/
def pull {I : Type*} [Fintype I] [DecidableEq I] (B : Finset I) (p : Equiv.Perm I) :=
  univ.filter (fun i => p i ∈ B)

/-- **Every feasible overlap of two fixed binary success tables occurs under a tape permutation.**
On a finite uniform ticket pool of size $N$, tables of marginal success sizes $a,b$ can
have exactly $k$ common successes precisely when $k$ is at most both margins and
$a+b≤N+k$. For any such overlap the agreement count, plus $a+b$, is $N+2k$; the integer
agreement spectrum can therefore skip values even when all intermediate overlap counts
are attainable. Empty pools and constant tables are included.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, alternative deterministic random-tape model, p. 117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book specifies randomized verdicts
on deterministic tape inputs. Proved here. -/
theorem spectrum {I : Type*} [Fintype I] [DecidableEq I] (A B : Finset I) (k : Nat) :
    ((∃ p : Equiv.Perm I, (A ∩ pull B p).card=k) ↔
      k≤A.card ∧ k≤B.card ∧ A.card+B.card≤Fintype.card I+k) ∧
    ∀ p : Equiv.Perm I, ((A ∩ pull B p) ∪ (Aᶜ ∩ (pull B p)ᶜ)).card+A.card+B.card=
      Fintype.card I+2*(A ∩ pull B p).card := by
  classical
  have card (p : Equiv.Perm I) : (pull B p).card=B.card := by
    apply card_bij (fun i _ => p i)
    · simp [pull]
    · exact fun _ _ _ _ h => p.injective h
    · intro b hb; exact ⟨p.symm b,by simp [pull,hb],by simp⟩
  have perm (C : Finset I) (h : C.card=B.card) : ∃ p : Equiv.Perm I, pull B p=C := by
    let good : C ≃ B := Finset.equivOfCardEq h
    let bad : {i : I // i ∉ C} ≃ {i : I // i ∉ B} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,h])
    let p := Equiv.subtypeCongr good bad
    refine ⟨p,?_⟩; ext i; simp only [pull,mem_filter,mem_univ,true_and]; by_cases c : i ∈ C
    · have e : p i=good ⟨i,c⟩ := by simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos c]
      simp [e,c]
    · have e : p i=bad ⟨i,c⟩ := by simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg c]
      simp [e,c,(bad ⟨i,c⟩).property]
  constructor
  · constructor
    · rintro ⟨p,rfl⟩; have e := card_union_add_card_inter A (pull B p)
      have bound := (A ∪ pull B p).card_le_univ
      have sz := card p
      exact ⟨card_le_card inter_subset_left,(card_le_card inter_subset_right).trans_eq (card p),
        by omega⟩
    · rintro ⟨ka,kb,cap⟩; obtain ⟨X,xa,xk⟩ := exists_subset_card_eq ka
      have out : B.card-k≤Aᶜ.card := by rw [card_compl]; omega
      obtain ⟨Y,ya,yk⟩ := exists_subset_card_eq out
      have dis : Disjoint X Y :=
        Finset.disjoint_left.mpr (fun i hx hy => (mem_compl.mp (ya hy)) (xa hx))
      have sz : (X ∪ Y).card=B.card := by rw [card_union_of_disjoint dis,xk,yk]; omega
      obtain ⟨p,ep⟩ := perm (X ∪ Y) sz; refine ⟨p,?_⟩; rw [ep,←xk]; congr 1; ext i
      simp only [mem_inter,mem_union]; have := xa (x:=i); have := ya (x:=i); simp at *; grind
  · intro p; let C := pull B p
    have e : Aᶜ ∩ Cᶜ=(A ∪ C)ᶜ := by ext i; simp
    have dis : Disjoint (A ∩ C) (Aᶜ ∩ Cᶜ) := by apply Finset.disjoint_left.mpr; simp; grind
    change ((A ∩ C) ∪ (Aᶜ ∩ Cᶜ)).card+A.card+B.card=Fintype.card I+2*(A ∩ C).card
    rw [card_union_of_disjoint dis,e,card_compl]; have eq := card_union_add_card_inter A C
    have b : C.card=B.card := card p; have bound := (A ∪ C).card_le_univ; omega

end SeedRelabel
