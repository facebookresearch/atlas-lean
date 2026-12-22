/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.HiddenEdgeEndpointQuerySpine
public meta import CSLibExt.Complexity.BooleanFunctions.HiddenEdgeEndpointQuerySpine

open EdgeSpine Finset
example : spine 1 ({{0,1},{0,2}} : Finset (Finset Nat)) := by
  right; exact ⟨1,by decide,by unfold spine; decide⟩
