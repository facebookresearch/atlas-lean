/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Syntax
public import Mathlib.Basic.Rel
public import Mathlib.ModelTheory.Semantics

/-!
# Assignment and its forward postcondition formula

The relation on stores of an assignment `x := e` over a first-order structure, and the
formula `∃z. P[z/x] ∧ x = e[z/x]` that describes its strongest postcondition from a
precondition `P`, where the bound `z` stands for the old value of `x`.

## References

- Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*,
  CMU 15-414, lecture 11 (2022), §5, “Assignment”, pp. L11.7–L11.8.
  https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

universe u v w

/-- **Assignment relation `x := e`.** For a structure with domain $M$, the relation on stores
$s : \alpha \to M$ that pairs each store $s$ with $s[x \mapsto v]$, where $v$ is the value of
the term $e$ in $s$: only $x$ changes. The term $e$ has no bound variables. -/
def assignRel {L : Language.{u, v}} {M : Type*} [L.Structure M] {α : Type w}
    [DecidableEq α] (x : α) (e : L.Term (α ⊕ Fin 0)) :
    SetRel (α → M) (α → M) :=
  {(s, t) | t = Function.update s x (e.realize (Sum.elim s fun i => i.elim0))}

/-- **Forward-assignment postcondition formula.** For a formula $P$, a term $e$ and variables
$x$ and $z$, the formula $\exists y.\ P' \land x = e'$, where $y$ is a new bound variable and
$P'$ and $e'$ are $P$ and $e$ with every free occurrence of $x$ or of $z$ replaced by $y$; the
$x$ on the left of the equality stays free. When $z \ne x$ and $z$ is free in neither $P$ nor
$e$, this is $\exists z.\ P[z/x] \land x = e[z/x]$, where $[z/x]$ renames the free variable $x$
to $z$: the bound $z$ stands for the old value of $x$, and the free $x$ for its new value. -/
def assignForward {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (P : L.Formula α) (e : L.Term (α ⊕ Fin 0)) (x z : α) : L.Formula α :=
  let f : α → α := Function.update id x z
  let g : α → α ⊕ Fin 1 := Function.update Sum.inl z (Sum.inr 0)
  let h : α ⊕ Fin 0 → α ⊕ Fin 1 := Sum.elim g fun i => i.elim0
  let Prenamed : L.Formula α := rename f P
  let erenamed : L.Term (α ⊕ Fin 0) := renameTerm f e
  let Pbody : L.BoundedFormula α 1 := BoundedFormula.relabel g Prenamed
  let ebody : L.Term (α ⊕ Fin 1) := erenamed.relabel h
  let eq : L.BoundedFormula α 1 := (Term.var (Sum.inl x)).bdEqual ebody
  let body : L.BoundedFormula α 1 := Pbody ⊓ eq
  body.ex

end Cslib.Logic.FOL
