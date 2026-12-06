/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
[OWR-4792-011] Amenability of Thompson's Group F.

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

/-! Source record `OWR-4792-011`. -/

open CannonFloydParry (ThompsonGroupF)

/-- [OWR-4792-011] Thompson's group `F` is amenable (canonical Følner
predicate `IsAmenable`). -/
def conjecture : Prop := _root_.IsAmenable ThompsonGroupF

/--
Claimed not to hold (unrefereed): F is nonamenable. Kourovka 12.20: 'No, it is not amenable (AI solution confirmed
by S.-H. Kim and Y. Lodha)'. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: Sang-hyun Kim and Yash Lodha, A note on the
proof of nonamenability of F (2026), https://arxiv.org/abs/2610.18360; The Kourovka Notebook,
21st edition, arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved
from `OpenConjectures/GroupTheory/ThompsonGroupFAmenable`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted
