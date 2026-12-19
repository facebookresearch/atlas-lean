/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic

/-! # Row signatures of two-speaker protocol trees -/

@[expose] public section
namespace RowSignature
open MathlibExt.Computability.CommunicationComplexity

/-- **List the row holder's potential answers, even in branches not taken.**
Use preorder on the fixed protocol. At a column node include both child signatures but
no new bit. This is not the exchanged transcript: it is independent of the column input
and may be exponentially longer than one path of the interactive protocol.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 6, p. 232 and §12.1, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the row encoding used here for
the distinct-row exercise. -/
def signature {X Y : Type*} : Protocol X Y → X → List Bool
  | .output _,_ => []
  | .alice f l r,x => f x :: (signature l x ++ signature r x)
  | .bob _ l r,x => signature l x ++ signature r x

/-- **Count the binary tests controlled by the row holder in the entire tree.**
Column tests consume communication during an execution but do not take a slot in the
fixed signature. The count is zero for a constant protocol.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 6, p. 232 and §12.1, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies an input-independent
length for the encoding. -/
def slots {X Y : Type*} : Protocol X Y → Nat
  | .output _ => 0
  | .alice _ l r => 1+slots l+slots r
  | .bob _ l r => slots l+slots r

private theorem len {X Y : Type*} (p : Protocol X Y) (x : X) : (signature p x).length=slots p := by
  induction p <;> simp [signature,slots, *]; omega

private theorem split {x y a b : List Bool} (h : x ++ a = y ++ b) (len : x.length = y.length) :
    x=y ∧ a=b := by
  have e := congrArg (List.take x.length) h; have hl : x=y := by simpa [len] using e
  subst y; exact ⟨rfl,List.append_cancel_left h⟩

/-- **Distinct output rows force distinct fixed signatures in any interactive protocol.**
Assume the row-input type is finite and no two rows of the computed Boolean table agree
at every column. Then the number of rows is at most $2^s$, where $s$ counts all row-owned
nodes. A tree of depth $d$ has $s+1\le 2^d$. In particular a table with $2^n$ distinct
rows forces $n\le s$. The argument concerns two-way communication, not just one-way codes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 12 exercises, Exercise 6, p. 232 and §12.1, pp. 221–222,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise hints at a rank argument.
This proves the bound from the tree's local answer functions instead. -/
theorem diversity {X Y : Type*} [Fintype X] (p : Protocol X Y) (f : X → Y → Bool)
    (ok : p.Computes f) (distinct : Function.Injective f) :
    Fintype.card X ≤ 2^(slots p) ∧ slots p+1 ≤ 2^p.depth := by
  have same (t : Protocol X Y) {x z : X} (e : signature t x=signature t z) :
      ∀ y, t.eval x y=t.eval z y := by
    induction t with
    | output => simp [Protocol.eval]
    | alice g l r il ir =>
      obtain ⟨v,h⟩ := List.cons.inj e; obtain ⟨a,b⟩ := split h ((len l x).trans (len l z).symm)
      intro y; cases bit : g z <;> simp [Protocol.eval,v,bit,il a y,ir b y]
    | bob g l r il ir =>
      obtain ⟨a,b⟩ := split e ((len l x).trans (len l z).symm)
      intro y; cases bit : g y <;> simp [Protocol.eval,bit,il a y,ir b y]
  let enc := fun x : X => (⟨signature p x,len p x⟩ : List.Vector Bool (slots p))
  have inj : Function.Injective enc := by
    intro x z e; apply distinct; funext y; rw [←ok,←ok]; exact same p (congrArg Subtype.val e) y
  let D := Equiv.vectorEquivFin Bool (slots p)
  have small := Fintype.card_le_of_injective (D ∘ enc) (D.injective.comp inj)
  refine ⟨by simpa [D] using small,?_⟩
  clear small inj enc D same ok distinct f
  induction p with
  | output => simp [slots,Protocol.depth]
  | alice g l r il ir | bob g l r il ir =>
    have a := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left l.depth r.depth)
    have b := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right l.depth r.depth)
    simp only [slots,Protocol.depth,pow_succ]; omega

end RowSignature
