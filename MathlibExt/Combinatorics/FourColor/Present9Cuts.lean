/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/present9.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Present9Cut1
public import MathlibExt.Combinatorics.FourColor.Present9Cut2
public import MathlibExt.Combinatorics.FourColor.Present9Cut3
public import MathlibExt.Combinatorics.FourColor.Present9Cut4
public import MathlibExt.Combinatorics.FourColor.Present9Cut5
public import MathlibExt.Combinatorics.FourColor.Present9Cut6
public import MathlibExt.Combinatorics.FourColor.Present9Cut7
public import MathlibExt.Combinatorics.FourColor.Present9Cut8

/-!
# Presentation for hub size 9: hubcap search table

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`present9.v`): the table of separately checked hubcap search subtrees of the presentation
for hub size 9.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor.Present9

/-- The cut hubcap search subtrees of the hub size 9 presentation. -/
def c2holes : List (Part × ℕ × ℤ × List C2Dir) :=
  cut1Entries ++ (cut2Entries ++ (cut3Entries ++ (cut4Entries ++ (cut5Entries ++ (cut6Entries ++
    (cut7Entries ++ cut8Entries))))))

theorem c2holes_ok : ∀ e ∈ c2holes,
    c2At e.1.size theRedpart (theDruleFork e.1.size).1 (theDruleFork e.1.size).2 e = true := by
  unfold c2holes
  intro e he
  refine (List.mem_append.1 he).elim (cut1Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut2Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut3Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut4Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut5Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut6Entries_ok e) (fun he => ?_)
  refine (List.mem_append.1 he).elim (cut7Entries_ok e) (fun he => ?_)
  exact cut8Entries_ok e he

end MetaMathlibExt.FourColor.Present9
