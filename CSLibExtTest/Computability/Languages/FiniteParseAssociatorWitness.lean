/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.FiniteParseAssociatorWitness
public meta import CSLibExt.Computability.Languages.FiniteParseAssociatorWitness

open ParseAssoc FreeMagma
private def op (a b : Bool) := !(a && b)
private def l : FreeMagma Bool := .mul (.mul (.of true) (.of false)) (.of false)
private def r : FreeMagma Bool := .mul (.of true) (.mul (.of false) (.of false))
#guard yield l == yield r
#guard value id op l != value id op r
example (l r : FreeMagma Bool) (h : yield l=yield r) :
    value id (fun a _ : Bool => a) l=value id (fun a _ : Bool => a) r :=
  ((witness id (fun a _ : Bool => a)).1.2 (by intros; rfl)) l r h
