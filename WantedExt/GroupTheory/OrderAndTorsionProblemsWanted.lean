/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.WordProblemSolvableShared
public import CSLibExt.Computability.Decidability.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.OrderAndTorsionProblemsWanted

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- The order problem for the finite family evaluated by `φ` is solvable when an algorithm
computes the exact order of every signed word. Mathlib's `orderOf` returns the least positive
exponent giving the identity, or `0` for infinite order; thus `0` encodes the page's `∞`.
When `φ` is surjective, its images of the free generators generate the group. -/
def OrderProblemSolvable {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) : Prop :=
  Computable (fun w : Word n => orderOf (φ (FreeGroup.mk w)))

/-- The torsion problem for the finite family evaluated by `φ` is solvable when a total
multi-stack machine decides whether each signed word represents an element of finite order.
This is also called the order problem when that problem is posed as a decision problem. -/
def TorsionProblemSolvable {G : Type*} [Group G] {n : ℕ}
    (φ : FreeGroup (Fin n) →* G) : Prop :=
  Cslib.Decidability.TM2Decidable (fun w : Word n => IsOfFinOrder (φ (FreeGroup.mk w)))

/-- Solvability of the order problem and of the torsion problem is independent of the finite
generating family of a group. Signed words use `true` for a generator and `false` for its
inverse, and their canonical evaluation is `φ (FreeGroup.mk w)` or `ψ (FreeGroup.mk w)`.
The surjectivity hypotheses express that both finite families generate `G`; no finite
presentation or solvable word problem is assumed. Exact order computation uses `0` to encode
infinite order, while the torsion problem asks only whether the order is finite.

Sources: J. McCool, "Unsolvable problems in groups with solvable word problem", Canadian
Journal of Mathematics 22 (1970), 836–838, Section 1, doi:10.4153/CJM-1970-094-6;
J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the
Brin–Thompson group 2V", arXiv:1405.0982v1, Section 1, doi:10.1090/tran/6963;
P. Gillibert, "An automaton group with undecidable order and Engel problems",
arXiv:1710.09733v2, Section 2, doi:10.1016/j.jalgebra.2017.11.049. -/
public theorem_wanted orderAndTorsionProblems_generatingSetIndependent
    {G : Type*} [Group G] {m n : ℕ}
    (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    (OrderProblemSolvable φ ↔ OrderProblemSolvable ψ) ∧
      (TorsionProblemSolvable φ ↔ TorsionProblemSolvable ψ)

end MathlibExt.GroupTheory.OrderAndTorsionProblemsWanted
