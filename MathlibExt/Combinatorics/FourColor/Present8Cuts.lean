/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present8.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present8Cut1
public import MathlibExt.Combinatorics.FourColor.Present8Cut2
public import MathlibExt.Combinatorics.FourColor.Present8Cut3
public import MathlibExt.Combinatorics.FourColor.Present8Cut4
public import MathlibExt.Combinatorics.FourColor.Present8Cut5

/-!
# Presentation for hub size 8: hubcap search table

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present8.v`): the table of separately checked hubcap search subtrees of the presentation
for hub size 8.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present8

/-- The cut hubcap search subtrees of the hub size 8 presentation. -/
def c2holes : List (Part × ℕ × ℤ × List C2Dir) :=
  cut1Entries ++ (cut2Entries ++ (cut3Entries ++ (cut4Entries ++ cut5Entries)))

theorem c2holes_ok : ∀ e ∈ c2holes,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  unfold c2holes
  intro e he
  refine (List.mem_append.1 he).elim (cut1Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut2Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut3Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut4Entries_ok e) (fun he => ?_)
  exact cut5Entries_ok e he

end MetaMathlibExt.FourColor.Present8
