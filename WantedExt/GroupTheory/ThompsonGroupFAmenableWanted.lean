/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Amenability of Thompson's Group F.

Is Thompson's group F amenable; equivalently, does it support a finitely
additive translation-invariant probability measure?
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted

open CannonFloydParry (ThompsonGroupF)

/-- The statement that Thompson's group `F` is amenable (canonical Følner
predicate `IsAmenable`). -/
def conjecture : Prop := _root_.IsAmenable ThompsonGroupF

/--
The negation of `conjecture`, as a statement: Thompson's group `F` is not amenable, in the sense of
the Følner predicate `IsAmenable`.

Cannon, Floyd and Parry (1996) report that Geoghegan conjectured in 1979 that `F` is not amenable,
and that "it is still unknown whether or not F is amenable": J. W. Cannon, W. J. Floyd and W. R.
Parry, *Introductory notes on Richard Thompson's groups*, Enseign. Math. (2) 42 (1996), 215–256, §4,
p. 227.

OpenAI's preprint *Thompson's group F is nonamenable* (OpenAI Math Release, 23 September 2026), an
unrefereed manuscript, claims in its main theorem that `F` is not amenable; S.-h. Kim and Y. Lodha,
*A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026), an unrefereed preprint, give
an exposition of that proof.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted
