/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ProxyActivationFiber
import Mathlib.Tactic

open MathlibExt.GameTheory.ProxyActivationFiber

example (i : Bool) : ballot id (fun _ => 0) (by simp) Bool.not Finset.univ i = Bool.not i := by
  have h := ((fiber id (fun _ : Bool => 0) (by simp) Bool.not Bool.not).1 Finset.univ).2 (by simp)
  exact congrFun h.2 i
