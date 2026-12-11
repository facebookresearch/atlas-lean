/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-15.42`), CC BY 4.0.
# The Ore condition for the group algebra of Thompson's group F

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 15.42 (V. S. Guba).
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka15Problem42Wanted

open CannonFloydParry (ThompsonGroupF)

/-- The Ore condition in the form of Kourovka 15.42: for any `a, b` there are `u, v`, not both
zero, with `a * u = b * v`. -/
def SatisfiesOreCondition (R : Type*) [Semiring R] : Prop :=
  ∀ a b : R, ∃ u v : R, a * u = b * v ∧ (u ≠ 0 ∨ v ≠ 0)

/-- Kourovka 15.42: for every field `k`, the group algebra `k[F]` of R. Thompson's group `F`
satisfies the Ore condition. (A negative answer would show that `F` is not amenable; by the
editors' 2026 comment the problem is equivalent to the amenability of `F`, Kourovka 12.20.) -/
def conjecture : Prop :=
  ∀ (k : Type) [Field k], SatisfiesOreCondition (MonoidAlgebra k ThompsonGroupF)

-- Carried source audit `KOU-15.42` (see the Moved/ record).

-- Moved from `OpenConjectures/GroupTheory/Kourovka15Problem42`.
/-- **The group ring of Thompson's group F does not satisfy the Ore condition (claim).**
For some field $k$, the group algebra $k[F]$ of R. Thompson's group $F$ does not satisfy
`SatisfiesOreCondition`. This is the negation of `conjecture` (Kourovka Notebook, Problem 15.42).

Sources:
- E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka
  Notebook*, arXiv:1401.0300v48, <https://arxiv.org/abs/1401.0300v48> (Problem 15.42, V. S. Guba;
  its comment of 2026: "If the answer is positive, then $F$ is amenable (so problem 15.42 is
  equivalent to 12.20)").
- S.-h. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026),
  <https://arxiv.org/abs/2610.18360> (Theorem 0.1, unrefereed: they state that $F$ is nonamenable,
  citing a preprint by OpenAI, 23 September 2026, unrefereed).
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka15Problem42Wanted
