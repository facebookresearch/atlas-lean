/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedParseOutgroupObstructions
public meta import CSLibExt.Computability.Languages.OrderedParseOutgroupObstructions

open OutgroupCut
example : ¬Safe (fun i j k => i=0 ∧ j=2 ∧ k=1) 0 3 2 := by
  intro h; have e := h 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide); omega
