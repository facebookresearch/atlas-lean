/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.FixedSizeStatePoolImageInversion
public meta import CSLibExt.Computability.Automata.FixedSizeStatePoolImageInversion

open PoolImage
example : Same 2 (id : Bool → Bool) (!·) := by unfold Same; decide
