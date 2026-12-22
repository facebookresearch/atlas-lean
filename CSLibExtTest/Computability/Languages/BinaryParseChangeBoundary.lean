/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryParseChangeBoundary
public meta import CSLibExt.Computability.Languages.BinaryParseChangeBoundary

open ParseChanges FreeMagma
#guard score (.mul (.of true) (.of false)) == (1,none)
#guard score (.mul (.of false) (.mul (.of true) (.of false))) == (1,some false)
private def t : FreeMagma Bool := .mul (.mul (.of false) (.of false)) (.mul (.of true) (.of true))
#guard score t == (1,none)
example : Label t true 1 ∧ Label t false 1 :=
  ⟨((boundary t).2.1 true).2 (by decide),((boundary t).2.1 false).2 (by decide)⟩
