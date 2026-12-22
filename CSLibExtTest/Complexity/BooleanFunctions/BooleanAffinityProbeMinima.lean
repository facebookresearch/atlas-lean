/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.BooleanAffinityProbeMinima
public meta import CSLibExt.Complexity.BooleanFunctions.BooleanAffinityProbeMinima

open AffineProbe
private def conj (x : Bool → Bool) := x true && x false
example : ¬Affine conj := by
  intro h; have e := h (fun _ => false) id Bool.not; contradiction
example : Affine (fun x : Bool → Bool => !(x false)) := by
  intro x y z; dsimp only; cases x false <;> cases y false <;> cases z false <;> rfl
