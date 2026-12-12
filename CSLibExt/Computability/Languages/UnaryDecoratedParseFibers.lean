/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Unary chain decorations of ordered binary parse skeletons -/

@[expose] public section
namespace UnaryFiber
open Finset

/-- **A skeleton consists of terminal nodes and ordered binary forks.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes full binary parse shapes. Defined here. -/
inductive Shape where
  | tip | fork (l r : Shape)
  deriving DecidableEq

/-- **Addresses distinguish all nodes of a given skeleton, including its root and leaves.**
The left and right copies of equal-looking subtrees have disjoint addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered binary trees. Defined here. -/
abbrev Addr : Shape → Type
  | .tip => Unit | .fork l r => Unit ⊕ (Addr l ⊕ Addr r)

/-- **The finite address inventory includes each skeleton node once.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the ordered child positions. Defined here. -/
@[instance_reducible] def slots : (s : Shape) → Fintype (Addr s)
  | .tip => inferInstanceAs (Fintype Unit)
  | .fork l r => letI := slots l; letI := slots r
                 inferInstanceAs (Fintype (Unit ⊕ (Addr l ⊕ Addr r)))

/-- **A parse over a specified skeleton may have unary nodes at arbitrary positions.**
A unary node preserves the contracted skeleton index. There are no unary rule labels or
additional compatibility tests.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes unit productions and binary parse shapes. Defined here. -/
inductive Parse : Shape → Type where
  | leaf : Parse .tip | pair {l r} (x : Parse l) (y : Parse r) : Parse (.fork l r)
  | unary {s} (x : Parse s) : Parse s

/-- **The unary budget charges exactly the nodes removed by contraction.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
eliminating unit productions. Defined here. -/
def budget {s : Shape} : Parse s → Nat
  | .leaf => 0 | .pair x y => budget x+budget y | .unary x => budget x+1

/-- **A unary chain prefixes a parse without changing its contracted skeleton.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
unit productions. Defined here. -/
def wraps {s} : Nat → Parse s → Parse s | 0,p => p | n+1,p => .unary (wraps n p)

/-- **A root increment extends only the chain at the current root address.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the unary and binary shape setting. Defined here. -/
def addRoot : (s : Shape) → Nat → (Addr s → Nat) → Addr s → Nat
  | .tip,n,f => fun _ => f ()+n
  | .fork _ _,n,f => Sum.elim (fun _ => f (.inl ())+n) (fun x => f (.inr x))

/-- **The address profile reads the number of unary nodes above each skeleton node.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes unit productions. Defined here. -/
def read {s : Shape} : Parse s → Addr s → Nat
  | .leaf => fun _ => 0
  | .pair x y => Sum.elim (fun _ => 0) (Sum.elim (read x) (read y))
  | .unary p => addRoot _ 1 (read p)

/-- **Expansion inserts the prescribed number of unary nodes at every address.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
unary links and binary forks. Defined here. -/
def build : (s : Shape) → (Addr s → Nat) → Parse s
  | .tip,f => wraps (f ()) .leaf
  | .fork l r,f => wraps (f (.inl ())) (.pair (build l (fun i => f (.inr (.inl i))))
      (build r (fun i => f (.inr (.inr i)))))

/-- **A budgeted expansion is equivalent to a multiset of skeleton addresses.**
Multiplicity records the number of consecutive unary nodes immediately above that node.
If the skeleton has $N$ nodes and the exact budget is $k$, there are $\binom{N+k-1}{k}$
different expansions. In particular, budget zero gives only the original skeleton.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15; §5.9, unit productions, pp. 16–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes unit productions. Proved here. -/
theorem census (s : Shape) (k : Nat) :
    Nonempty ({p : Parse s // budget p=k} ≃ Sym (Addr s) k) ∧
    Nat.card {p : Parse s // budget p=k}=(Nat.card (Addr s)+k-1).choose k := by
  classical
  let inst (s : Shape) := slots s
  have pile {s} (n) (p : Parse s) : read (wraps n p)=addRoot s n (read p) := by
    induction n with
    | zero => cases s <;> funext i <;> cases i <;> rfl
    | succ n ih => simp only [wraps,read,ih]; cases s <;> funext i <;> cases i <;> rfl
  have restore (s : Shape) (f : Addr s → Nat) : read (build s f)=f := by
    induction s with
    | tip => funext i; cases i; simp [build,pile,read,addRoot]
    | fork l r il ir => funext i; rcases i with (_|i|i) <;> simp [build,pile,read,addRoot,il,ir]
  have restoreP {s} (p : Parse s) : build s (read p)=p := by
    induction p with
    | leaf => rfl
    | pair x y ix iy => simp [read,build,wraps,ix,iy]
    | @unary s p ih =>
      cases s with
      | tip => exact congrArg Parse.unary ih
      | fork l r => exact congrArg Parse.unary ih
  have bill {s} (p : Parse s) : ∑ i,read p i=budget p := by
    induction p with
    | leaf => simp [read,budget,Addr]
    | @pair l r x y ix iy =>
      change (∑ i : Unit ⊕ (Addr l ⊕ Addr r),_) = _
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]; simp [read,budget,ix,iy]
    | @unary s p ih =>
      rw [budget,←ih]; cases s with
      | tip => change (∑ i : Unit,_)=(∑ i : Unit,_)+1; simp [read,addRoot]
      | fork l r =>
        change (∑ i : Unit ⊕ (Addr l ⊕ Addr r),_)=(∑ i : Unit ⊕ (Addr l ⊕ Addr r),_)+1
        rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
        simp [read,addRoot,add_comm,add_assoc]
  let e : {p : Parse s // budget p=k} ≃ {f : Addr s → Nat // ∑ i,f i=k} := {
    toFun := fun p => ⟨read p.val,(bill p.val).trans p.property⟩
    invFun := fun f => ⟨build s f.val,by rw [←bill,restore]; exact f.property⟩
    left_inv := fun p => Subtype.ext (restoreP p.val)
    right_inv := fun f => Subtype.ext (restore s f.val) }
  let e' := e.trans (Sym.equivNatSumOfFintype (Addr s) k).symm
  exact ⟨⟨e'⟩,(Nat.card_congr e').trans (Sym.natCard_sym_eq_choose (Addr s) k)⟩

end UnaryFiber
