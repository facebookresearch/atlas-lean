/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Minimal sensitive blocks and the coordinates needed in a certificate -/

@[expose] public section
namespace BlockTransversals
open Finset

/-- **Flip exactly the coordinates of the supplied block.**
All coordinates outside the finite set keep their original bit. No monotonicity of the
Boolean test is assumed; a superset of a sensitive block need not be sensitive.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19 and proof of Theorem 11.21, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the block modifications in
the definition of block sensitivity. -/
def flip {I : Type*} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) :=
  if i ∈ B then !(x i) else x i

/-- **A minimal block changes the value and no proper subblock changes it.**
Minimality is by inclusion, not by cardinality among all possible blocks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19 and proof of Theorem 11.21, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This singles out the essential
obstructions in the certificate argument. -/
def MinBlock {I : Type*} [DecidableEq I] (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) :=
  f (flip x B)≠f x ∧ ∀ S ⊂ B, f (flip x S)=f x

/-- **A coordinate certificate forces the value on every consistent input.**
The bits are pinned to those of the particular input; none of the remaining positions
is restricted. The empty set is allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19 and proof of Theorem 11.21, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the local certificate used in
the argument bounding certificate size. -/
def Cert {I : Type*} (f : (I → Bool) → Bool) (x : I → Bool) (C : Finset I) :=
  ∀ y, (∀ i ∈ C, y i=x i) → f y=f x

/-- **Minimal certificates are precisely minimal transversals of the minimal sensitive blocks.**
At a fixed input of a Boolean function of finitely many coordinates, a coordinate set $C$ is a
certificate if and only if it meets every inclusion-minimal sensitive block. A certificate $C$
is inclusion-minimal if and only if for every $i\in C$ some such block meets $C$ exactly in
$\{i\}$. This private-block condition detects inclusion minimality without requiring the
blocks to be pairwise disjoint.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.4, Definition 11.19 and proof of Theorem 11.21, p. 217,
<https://theory.cs.princeton.edu/complexity/book.pdf>. That proof shows that a set which is
not a certificate misses some sensitive block. The converse, that a certificate meets every
sensitive block, follows from the definitions of certificates and block flips (§11.1,
Definition 11.7, p. 213 (not read; unverified), and §11.4, Definition 11.19). The
minimal-block and private-hit refinements are derived here. -/
theorem privateHits {I : Type*} [Finite I] [DecidableEq I] (f : (I → Bool) → Bool) (x : I → Bool)
    (C : Finset I) :
    (Cert f x C ↔ ∀ B, MinBlock f x B → (C ∩ B).Nonempty) ∧
    ((Cert f x C ∧ ∀ S ⊂ C, ¬Cert f x S) ↔
      Cert f x C ∧ ∀ i ∈ C, ∃ B, MinBlock f x B ∧ C ∩ B={i}) := by
  classical
  let _ := Fintype.ofFinite I
  have shrink (B : Finset I) (h : f (flip x B)≠f x) : ∃ S ⊆ B, MinBlock f x S := by
    induction B using Finset.strongInductionOn; rename_i B ih
    by_cases smaller : ∃ S ⊂ B, f (flip x S)≠f x
    · obtain ⟨S,sub,bad⟩ := smaller; obtain ⟨R,rs,m⟩ := ih S sub bad; exact ⟨R,rs.trans sub.le,m⟩
    · exact ⟨B,Subset.rfl,h,by push Not at smaller; exact smaller⟩
  have hits (S : Finset I) : Cert f x S ↔ ∀ B, MinBlock f x B → (S ∩ B).Nonempty := by
    constructor
    · intro c B m; by_contra! no; apply m.1; apply c; intro i hi
      have out : i ∉ B := by intro j; have := Finset.mem_inter.mpr ⟨hi,j⟩; grind
      simp [flip,out]
    · intro h y agree; by_contra bad
      let D := univ.filter (fun i => x i≠y i)
      have eq : flip x D=y := by funext i; cases e : x i <;> cases g : y i <;> simp [flip,D,e,g]
      obtain ⟨B,sub,m⟩ := shrink D (eq ▸ bad)
      obtain ⟨i,him⟩ := h B m; have ⟨si,bi⟩ := mem_inter.mp him
      have ne := (mem_filter.mp (sub bi)).2; exact ne (agree i si).symm
  refine ⟨hits C,?_⟩; constructor
  · rintro ⟨c,minimal⟩; refine ⟨c,?_⟩; intro i hi
    have fail := minimal _ (erase_ssubset hi); rw [hits] at fail; push Not at fail
    obtain ⟨B,m,miss⟩ := fail; refine ⟨B,m,?_⟩; have yes := (hits C).1 c B m
    have only (j : I) (m : j ∈ C ∩ B) : j=i := by
      by_contra ne; obtain ⟨cj,bj⟩ := mem_inter.mp m
      have contra : j ∈ C.erase i ∩ B := mem_inter.mpr ⟨mem_erase.mpr ⟨ne,cj⟩,bj⟩
      simp [miss] at contra
    obtain ⟨j,hj⟩ := yes; have eq := only _ hj; subst j
    ext j; exact ⟨fun h => mem_singleton.mpr (only j h),fun h => mem_singleton.mp h ▸ hj⟩
  · rintro ⟨c,privateB⟩; refine ⟨c,?_⟩; intro S ss cs
    obtain ⟨i,ci,ni⟩ := Finset.exists_of_ssubset ss
    obtain ⟨B,m,e⟩ := privateB i ci; obtain ⟨j,hj⟩ := (hits S).1 cs B m
    have jc : j ∈ C ∩ B := mem_inter.mpr ⟨ss.le (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩
    rw [e,mem_singleton] at jc; exact ni (jc ▸ (mem_inter.mp hj).1)

end BlockTransversals
