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

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-4792-011`), CC BY 4.0. The record gives its source as S.-D. Friedman, M. Magidor and W. H.
Woodin, Set Theory, Oberwolfach Report 2/2011, Oberwolfach Rep. 8 (2011), no. 1, 85–140,
https://doi.org/10.4171/owr/2011/02. -/

open CannonFloydParry (ThompsonGroupF)

/-- The statement that Thompson's group `F` is amenable (canonical Følner
predicate `IsAmenable`).

Source: J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's
groups*, Enseign. Math. (2) 42 (1996), 215–256, §4, p. 227, <https://doi.org/10.5169/seals-87877>;
M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*, Invent.
Math. 79 (1985), 485–498, <https://doi.org/10.1007/BF01388519>.
-/
def conjecture : Prop := _root_.IsAmenable ThompsonGroupF

/--
The negation of `conjecture`, as a statement: Thompson's group `F` is not amenable, in the sense of
the Følner predicate `IsAmenable`.

Cannon, Floyd and Parry (1996, §4, p. 227) report that Geoghegan conjectured in 1979 that `F` is not
amenable, and write that Brin and Squier proved "that F does not contain a non-Abelian free
subgroup, but it is still unknown whether or not F is amenable".

OpenAI's preprint *Thompson's group F is nonamenable* (OpenAI Math Release, 23 September 2026), an
unrefereed manuscript, claims in its main theorem that `F` is not amenable; S.-h. Kim and Y. Lodha,
*A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026), is another unrefereed
preprint.

Sources: J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's
groups*, Enseign. Math. (2) 42 (1996), 215–256, §4, p. 227, <https://doi.org/10.5169/seals-87877>;
M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*, Invent.
Math. 79 (1985), 485–498, <https://doi.org/10.1007/BF01388519>; OpenAI, *Thompson's group F is
nonamenable* (23 September
2026), <https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Thompsons-group-F-is-nonamenable-September-23-2026>;
S.-h. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360
(2026), <https://arxiv.org/abs/2610.18360>.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted
