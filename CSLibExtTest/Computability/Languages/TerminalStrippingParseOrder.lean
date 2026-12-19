/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TerminalStrippingParseOrder
public meta import CSLibExt.Computability.Languages.TerminalStrippingParseOrder

open StripOrder BinaryTree
private def skew := node () (perfect 1) nil
#guard order skew == 1
example : strip skew=some nil := rfl
#guard order (perfect 4) == 4
#guard (perfect 4).numLeaves == 16
example : (fun z : Option (BinaryTree Unit) => z.bind strip)^[4] (some (perfect 4))=some nil :=
  (lifetime (perfect 4)).1
