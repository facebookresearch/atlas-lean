/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! # A single parity bit forces every adjacent-rank comparison -/

@[expose] public section
namespace OrderParity
open Finset Equiv

/-- **A comparison transcript lists ordered pairs of key identities from weaker to stronger.**
A permutation assigns the keys their true distinct ranks, numbered from zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary tests and
transcripts. Defined here. -/
def Fits {n : Nat} (T : Finset (Fin n × Fin n)) (p : Perm (Fin n)) := ∀ e ∈ T,p e.1<p e.2

/-- **The consecutive-rank chain consists of the key pairs separated by exactly one rank.**
For $n+1$ keys it has $n$ entries; a one-key population needs none.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the query setting.
Defined here. -/
def chain {n : Nat} (p : Perm (Fin (n + 1))) :=
  univ.image (fun i : Fin n => (p.symm i.castSucc,p.symm i.succ))

/-- **Fixing just the permutation sign requires the same certificate as fixing the whole order.**
Assume $n+1$ distinct keys and a transcript truthful for their ranking. Sign is fixed
across all compatible rankings exactly when the ranking itself is fixed, equivalently
when the transcript contains every consecutive-rank pair. A missing comparison admits
an opposite-sign compatible ranking. The minimum number of comparisons certifying sign
for a specified ranking is $n$, including zero for one key.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies binary queries; the
sign task is specified here. Proved here. -/
theorem certificate {n : Nat} (p : Perm (Fin (n + 1))) (T : Finset (Fin (n + 1) × Fin (n + 1)))
    (truth : Fits T p) :
    let parity := fun S => ∀ q,Fits S q → Perm.sign q=Perm.sign p
    (parity T ↔ chain p ⊆ T) ∧ (chain p ⊆ T ↔ ∀ q,Fits T q → q=p) ∧
    IsLeast {m | ∃ S,Fits S p ∧ parity S ∧ S.card=m} n := by
  classical
  intro parity
  have ordered {S} (h : chain p ⊆ S) (q) (ok : Fits S q) : q=p := by
    let f := p.symm.trans q
    have mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr
       (fun i => ok _ (h (mem_image_of_mem _ (mem_univ i))))
    have inv : StrictMono f.symm := by intro i j lt; apply mono.lt_iff_lt.mp; simpa using lt
    have fixed (i) : f i=i := le_antisymm (by simpa using inv.id_le (f i)) (mono.id_le i)
    apply Equiv.ext; intro x; simpa [f] using fixed (p x)
  have necessary (S) (ok : Fits S p) (cert : parity S) : chain p ⊆ S := by
    intro e em; obtain ⟨i,_,rfl⟩ := mem_image.mp em; by_contra miss
    let a := i.castSucc; let b := i.succ; let q := p.trans (Equiv.swap a b)
    have diff : a≠b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    have agree : Fits S q := by
      rintro ⟨u,v⟩ uv; have less := ok _ uv; change p u<p v at less
      have bad : ¬(p u=a ∧ p v=b) := by
        rintro ⟨eu,ev⟩; apply miss; change (p.symm a,p.symm b) ∈ S; simpa [←eu,←ev] using uv
      change Equiv.swap a b (p u)<Equiv.swap a b (p v)
      simp only [Equiv.swap_apply_def]; split_ifs <;> grind
    have sig := cert q agree
    change Perm.sign (p.trans (Equiv.swap a b))=_ at sig
    rw [Perm.sign_trans,Perm.sign_swap diff,neg_one_mul] at sig
    have val := congrArg (fun z : Intˣ => (z : Int)) sig
    have non := (Perm.sign p).ne_zero; simp at val; omega
  have test {S} (ok : Fits S p) : parity S ↔ chain p ⊆ S :=
    ⟨necessary S ok,fun h q qh => congrArg Perm.sign (ordered h q qh)⟩
  have valid : Fits (chain p) p := by intro e m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; simp
  have sz : (chain p).card=n := by
    rw [chain,card_image_of_injective,card_univ,Fintype.card_fin]; intro i j eq
    exact Fin.ext (congrArg (Fin.val (n:=n+1)) (p.symm.injective (congrArg Prod.fst eq)))
  exact ⟨test truth,⟨ordered,fun h => necessary _ truth (fun q qh => congrArg Perm.sign (h q qh))⟩,
    ⟨chain p,valid,(test valid).2 Subset.rfl,sz⟩,fun m ⟨S,h,c,e⟩ => by
      rw [←sz,←e]; exact card_le_card ((test h).1 c)⟩

end OrderParity
