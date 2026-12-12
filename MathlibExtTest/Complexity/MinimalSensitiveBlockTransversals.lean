/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.MinimalSensitiveBlockTransversals
public meta import MathlibExt.Complexity.MinimalSensitiveBlockTransversals

open BlockTransversals
example : Cert (fun y : Bool → Bool => y false) (fun _ => true) {false} := fun _ h => h _ (by simp)
example : ¬Cert (fun y : Bool → Bool => y false) (fun _ => true) ∅ := by
  intro h; have := h (fun _ => false) (by simp); contradiction
