/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BundleTransferIdentity
import Mathlib.Tactic

open MathlibExt.GameTheory.BundleTransferIdentity

example : totals (fun _ : Bool => ()) (fun i => if i then 8 else 1) (fun i => if i then 2 else 7)
    = (9, 9) := by norm_num [totals, Finset.filter_true]
