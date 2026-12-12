/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseForestFringeInventoryInversion
public meta import CSLibExt.Computability.Languages.ParseForestFringeInventoryInversion

open FringeBank FreeMagma
private def t : FreeMagma Bool := .mul (.of true) (.of true)
example : (fringe t).card=3 := by simp [t,fringe]
example : (children t).card=2 := by simp [t,children]
private def l : FreeMagma Bool := .of true
example : (fringe t).count l=2 := by decide
example : ¬∃ F : Multiset (FreeMagma Bool),F.bind fringe={t} := by
  rw [(invert ({t} : Multiset (FreeMagma Bool))).2.1]; decide
