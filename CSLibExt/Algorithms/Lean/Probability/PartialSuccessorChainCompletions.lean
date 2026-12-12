/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Completing partial successor tables by connecting chains -/

@[expose] public section
namespace ChainClose
open Equiv Function Finset

/-- **A completion may redirect only arrows whose reference targets are chain heads.**
The left summand names all heads; the right summand contains the other vertices. The
reference table closes each known chain back to its own head. Each internal successor
is fixed in every completion.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite random
choices. The reference table is local. Defined here. -/
def Fits {I J : Type*} (base f : Perm (I ⊕ J)) := ∀ x j,base x=Sum.inr j → f x=Sum.inr j

/-- **Linking redirects chain ends according to a permutation of the heads.**
All internal targets remain unchanged, even in chains of length one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite probabilistic
computations. Defined here. -/
def link {I J : Type*} (base : Perm (I ⊕ J)) (p : Perm I) : Perm (I ⊕ J) :=
  base.trans (p.sumCongr (Equiv.refl J))

/-- **Completing the table is equivalent to permuting just the path heads.**
Every bijective completion uses each free head once and never changes a prescribed
internal successor. Hence there are exactly $m!$ completed tables for $m$ known
chains, and uniform sampling of the head permutation samples completions uniformly.
The equivalence also works if the fixed part contains cycles not touching any head;
these cycles offer no additional choices.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite choices. The
completion equivalence is local. Defined here. -/
noncomputable def tables {I J : Type*} (base : Perm (I ⊕ J)) :
    Perm I ≃ {f : Perm (I ⊕ J) // Fits base f} := by
  classical
  let enc (p : Perm I) : {f : Perm (I ⊕ J) // Fits base f} :=
    ⟨link base p,by intro x j h; simp [link,h]⟩
  apply Equiv.ofBijective enc; constructor
  · intro p q eq; ext i; have e :=
      congrArg (fun x : {f : Perm (I ⊕ J) // Fits base f} => x.val (base.symm (Sum.inl i))) eq
    change (p.sumCongr (Equiv.refl J)) (base (base.symm (.inl i)))=
      (q.sumCongr (Equiv.refl J)) (base (base.symm (.inl i))) at e
    rw [base.apply_symm_apply] at e; exact Sum.inl.inj e
  · rintro ⟨f,valid⟩; let g := base.symm.trans f
    have fixed (j : J) : g (Sum.inr j)=Sum.inr j := valid _ _ (by simp)
    have image (i : I) : ∃ h,g (Sum.inl i)=Sum.inl h := by
      cases eq : g (Sum.inl i) with
      | inl h => exact ⟨_,rfl⟩
      | inr j => have e := g.injective (eq.trans (fixed j).symm); contradiction
    choose v ve using image
    have bi : Function.Bijective v := by
      constructor
      · intro a b h; exact Sum.inl.inj (g.injective (by rw [ve,ve,h]))
      · intro a; obtain ⟨z,hit⟩ := g.surjective (Sum.inl a); cases z with
        | inl i => exact ⟨i,Sum.inl.inj ((ve i).symm.trans hit)⟩
        | inr j => rw [fixed j] at hit; contradiction
    let p := Equiv.ofBijective v bi; refine ⟨p,Subtype.ext ?_⟩; ext x
    cases e : base x with
    | inr j => change (p.sumCongr (Equiv.refl J)) (base x)=f x; rw [e,valid x j e]; rfl
    | inl i => have z := ve i; change f (base.symm (Sum.inl i))=Sum.inl (p i) at z
               rw [←e,base.symm_apply_apply] at z
               change (p.sumCongr (Equiv.refl J)) (base x)=f x; rw [e]; exact z.symm

/-- **Contracting the known chains preserves which heads lie on the same directed cycle.**
If the reference returns from each head to itself after its positive chain length,
with no head strictly in between, then one contracted step takes exactly that many
full successor steps. Every later head visit is accounted for by a step of the
contracted permutation. The explicit sum of visited chain lengths gives its clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies deterministic steps
of a random table. Proved here. -/
theorem traversal {I J : Type*} [Fintype I] (base : Perm (I ⊕ J)) (p : Perm I)
    (len : I → Nat) (pos : ∀ i, 0 < len i)
    (ret : ∀ i, base^[len i] (Sum.inl i) = Sum.inl i)
    (inside : ∀ i, ∀ k, 0 < k → k < len i → ∃ j, base^[k] (Sum.inl i) = Sum.inr j) :
    let F := link base p
    let clock := fun (i : I) (t : Nat) => ∑ s ∈ range t,len (p^[s] i)
    (Nat.card {f : Perm (I ⊕ J) // Fits base f})=(Fintype.card I).factorial ∧
    (∀ i t,F^[clock i t] (Sum.inl i)=Sum.inl (p^[t] i)) ∧
    ∀ i j,(∃ t,F^[t] (Sum.inl i)=Sum.inl j) ↔ ∃ k,p^[k] i=j := by
  classical
  intro F clock
  have short (i : I) (k : Nat) (lt : k < len i) : F^[k] (Sum.inl i)=base^[k] (Sum.inl i) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',ih (by omega)]
                   obtain ⟨j,e⟩ := inside i (k+1) (by omega) lt
                   rw [iterate_succ_apply'] at e; simp [F,link,e]
  have hop (i) : F^[len i] (Sum.inl i)=Sum.inl (p i) := by
    cases e : len i with
    | zero => have := pos i; omega
    | succ k => have done' := short i k (by omega); have h := ret i
                rw [e,iterate_succ_apply'] at h; rw [iterate_succ_apply',done']; simp [F,link,h]
  have path (i t) : F^[clock i t] (Sum.inl i)=Sum.inl (p^[t] i) := by
    induction t with
    | zero => simp [clock]
    | succ t ih =>
      rw [show clock i (t+1)=len (p^[t] i)+clock i t by simp [clock,sum_range_succ,Nat.add_comm],
        iterate_add_apply,ih,hop,iterate_succ_apply']
  refine ⟨by rw [←Nat.card_congr (tables base),Nat.card_eq_fintype_card,Fintype.card_perm],path,?_⟩
  intro i j; constructor
  · rintro ⟨t,h⟩; induction t using Nat.strong_induction_on generalizing i with | ind t ih =>
      by_cases z : t=0; · subst t; exact ⟨0,Sum.inl.inj h⟩
      by_cases lt : t < len i
      · obtain ⟨u,e⟩ := inside i t (by omega) lt; rw [short _ _ lt,e] at h; contradiction
      · have step := ih (t-len i) (by have := pos i; omega) (p i) (by
                          rw [←hop i,←iterate_add_apply,show t-len i+len i=t by omega]; exact h)
        obtain ⟨k,rfl⟩ := step; exact ⟨k+1,iterate_succ_apply ..⟩
  · rintro ⟨k,rfl⟩; exact ⟨clock i k,path ..⟩

end ChainClose
