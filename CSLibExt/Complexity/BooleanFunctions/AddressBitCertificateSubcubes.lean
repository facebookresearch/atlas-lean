/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Certificates for a Boolean lookup table -/

@[expose] public section
namespace AddressCert
open Finset

/-- **The possible addresses agree with the observed input on the revealed address bits.**
No values of the table cells are used to eliminate addresses.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies certificates on
Boolean inputs. Defined here. -/
def cube {I : Type*} [Fintype I] [DecidableEq I] (x : I → Bool) (K : Finset I) :=
  (univ : Finset (I → Bool)).filter (fun y => ∀ i ∈ K,y i=x i)

/-- **A certificate forces the lookup result on every completion of the revealed bits.**
The address coordinates in $K$ and the table cells in $D$ are separate probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines certificates; the
operation here is table lookup. Defined here. -/
def Cert {I : Type*} (x : I → Bool) (f : (I → Bool) → Bool) (K : Finset I)
    (D : Finset (I → Bool)) := ∀ (y : I → Bool) (g : (I → Bool) → Bool),
  (∀ i ∈ K,y i=x i) → (∀ z ∈ D,g z=f z) → g y=f x

/-- **Minimal lookup certificates read exactly a monochromatic address cube and its fixed bits.**
Any certificate reads every cell in the cube of possible addresses; these cells must
carry the actual answer. It is inclusion-minimal exactly when there are no other read
cells. Removing a fixed address bit then opens at least one unread cell. Among all
certificates the minimum number of probes is the number of address bits plus one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines certificate size. The
lookup characterization is local. Proved here. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (x : I → Bool)
    (f : (I → Bool) → Bool) :
    let minimal := fun K D => Cert x f K D ∧
      ∀ J ⊆ K,∀ E ⊆ D,Cert x f J E → J=K ∧ E=D
    (∀ K D,Cert x f K D ↔ cube x K ⊆ D ∧ ∀ y ∈ cube x K,f y=f x) ∧
    (∀ K D,minimal K D ↔ D=cube x K ∧ ∀ y ∈ cube x K,f y=f x) ∧
    IsLeast {k | ∃ K D,Cert x f K D ∧ K.card+D.card=k} (Fintype.card I+1) := by
  classical
  intro minimal
  have mem (K y) : y ∈ cube x K ↔ ∀ i ∈ K,y i=x i := by simp [cube]
  have test (K D) : Cert x f K D ↔ cube x K ⊆ D ∧ ∀ y ∈ cube x K,f y=f x := by
    constructor
    · intro cert; have flat (y) (ym : y ∈ cube x K) : f y=f x := cert y f ((mem ..).1 ym) (by simp)
      refine ⟨?_,flat⟩; intro y ym; by_contra no
      let g (z : I → Bool) := if z=y then !(f x) else f z
      have bad := cert y g ((mem ..).1 ym) (by intro z zm; have ne : z≠y := fun e => no (e ▸ zm)
                                               simp [g,ne])
      simp [g] at bad
    · rintro ⟨sub,flat⟩ y g fixed known; have m := (mem K y).2 fixed
      exact (known y (sub m)).trans (flat y m)
  have card (K) : (cube x K).card=2^(Kᶜ.card) := by
    let e : {y // y ∈ cube x K} ≃ (↥(Kᶜ) → Bool) := {
      toFun := fun y i => y.val i
      invFun := fun z => ⟨fun i => if h : i ∈ K then x i else z ⟨i,mem_compl.mpr h⟩,
        (mem ..).2 (by intro i im; simp [im])⟩
      left_inv := by intro y; ext i; by_cases h : i ∈ K <;> simp [h,(mem K y.val).1 y.property]
      right_inv := by intro z; funext i; simp [(mem_compl.mp i.property)] }
    have h := Fintype.card_congr e
    change Fintype.card ↥(cube x K)=Fintype.card (↥(Kᶜ) → Bool) at h
    rw [Finset.card_compl]; simpa [Fintype.card_fun] using h
  refine ⟨test,?_,?_⟩
  · intro K D; constructor
    · rintro ⟨c,least⟩; obtain ⟨sub,flat⟩ := (test ..).1 c
      exact ⟨(least K Subset.rfl _ sub ((test ..).2 ⟨Subset.rfl,flat⟩)).2.symm,flat⟩
    · rintro ⟨rfl,flat⟩; refine ⟨(test ..).2 ⟨Subset.rfl,flat⟩,?_⟩
      intro J sub E es ce; have all' := ((test ..).1 ce).1
      have jk : J=K := by
        apply Subset.antisymm sub; intro i im; by_contra no
        let y (j) := if j=i then !(x i) else x j
        have ym : y ∈ cube x J := by
          apply (mem ..).2; intro j jm; have ne : j≠i := fun e => no (e ▸ jm)
          simp [y,ne]
        have bad := (mem ..).1 (es (all' ym)) i im; simp [y] at bad
      exact ⟨jk,Subset.antisymm es (jk ▸ all')⟩
  · have full : cube x univ={x} := by ext y; simp [cube,funext_iff]
    constructor
    · refine ⟨univ,{x},(test ..).2 ?_,by simp⟩; simp [full]
    · rintro _ ⟨K,D,ok,rfl⟩; have lb := card_le_card ((test ..).1 ok).1
      rw [card] at lb; have exp (j : Nat) : j+1 ≤ 2^j := by
        induction j with | zero => decide | succ j ih => rw [Nat.pow_succ]; omega
      have := exp Kᶜ.card; have := card_compl_add_card K; omega

end AddressCert
