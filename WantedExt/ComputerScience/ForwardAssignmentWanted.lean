/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.ForwardAssignment
public import Mathlib.Basic.Rel
public import Mathlib.ModelTheory.Semantics

/-!
# Forward assignment with an old-value witness

For a first-order language with equality, the strongest postcondition of an
assignment `x := e` from a precondition `P` is the existential formula
`∃z. P[z/x] ∧ x = e[z/x]`, where `z` is fresh and stands for the old value of
`x`. This is assignment in regular programs over first-order terms, not an IMP
command.

## References

- Frank Pfenning, *Weakest Preconditions and Strongest Postconditions*,
  CMU 15-414, lecture 11 (2022), §5, “Assignment”, the rule and its three
  worked examples, pp. L11.7–L11.8; §6, the proof of both directions of the
  assignment law, pp. L11.8–L11.9.
  https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

universe u v w

/-- **Forward assignment with an old-value witness.** Fix a first-order language
`L` with equality (in particular the language of arithmetic) and a structure
with domain `M`; a store assigns a value in `M` to every variable in `α`
(which has decidable equality). Let `e` be a term and `P` a formula. For a
variable `z` distinct from `x` and free in neither `P` nor `e`, a store `t`
belongs to the strongest postcondition `SP_{x:=e}(P)` exactly when
`t ⊨ ∃z. P[z/x] ∧ x = e[z/x]` (Pfenning, lecture 11, §5–§6): a set of stores
and a formula agree at every store. This is not an identity of formulas. -/
theorem_wanted forward_assignment_old_witness {L : Language.{u, v}} {M : Type*}
    [L.Structure M] {α : Type w} [DecidableEq α] (x z : α)
    (e : L.Term (α ⊕ Fin 0)) (P : L.Formula α)
    (hzx : z ≠ x) (hzP : z ∉ P.freeVarFinset) (hze : z ∉ e.varFinsetLeft)
    (t : α → M) :
    t ∈ SetRel.image (assignRel x e) {s | P.Realize s} ↔
      (assignForward P e x z).Realize t

end Cslib.Logic.FOL
