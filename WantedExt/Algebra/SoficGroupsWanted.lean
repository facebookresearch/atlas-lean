/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
ALG-033: The Sofic Groups Conjecture: every discrete countable group is
sofic.
-/
module

public import Mathlib.Basic.Countable.Defs
public import WantedExt.GroupTheory.ExistenceOfNonsoficGroupsWanted
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.SoficGroupsWanted

/-! Source record `ALG-033`. Soficity is the shared
`MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted.IsSofic`
predicate: every finite set admits, for every positive error, a finite
permutation model with approximately multiplicative and approximately
injective maps. -/

/-- [ALG-033] Every discrete countable group is sofic. (Discreteness is
automatic: no topology is imposed.) -/
def conjecture.{u} : Prop :=
  ∀ (G : Type u) (_ : Group G) (_ : Countable G),
    MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted.IsSofic G

/--
Claimed not to hold (unrefereed): Non-sofic groups exist: binary Leavitt unit group (OpenAI), torsion-free
examples (Fournier-Facio), wreath products and doubles (Kun-Thom), a torsion-free hyperbolic
example (Sandhu-Thom). Kourovka 21.86 marked solved. Kun-Thom and Sandhu-Thom provide
independent corroboration. This records only the registered targets as reported, unrefereed.
Retained companion definitions are not promoted to proved or wanted assertions; no external
proof was replayed or imported by this migration. Source: Francesco Fournier-Facio, A
torsion-free non-sofic group (2026), https://arxiv.org/abs/2608.02025; Gabor Kun and Andreas
Thom, Nonsofic wreath products of residually finite groups (2026),
https://arxiv.org/abs/2608.06222; Harjas Sandhu and Andreas Thom, An example of a non-sofic
hyperbolic group (2026), https://arxiv.org/abs/2610.24836; The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/Algebra/SoficGroups`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.SoficGroupsWanted
