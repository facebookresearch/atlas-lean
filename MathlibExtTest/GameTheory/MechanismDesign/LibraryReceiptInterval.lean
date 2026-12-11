/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LibraryReceiptInterval
import Mathlib.Tactic

open MathlibExt.GameTheory.LibraryReceiptInterval

example : receipts 2 (fun i : Bool => if i then 5 else 1) = 3 := by norm_num [receipts]
example : receipts 2 (fun _ : Bool => 3) = 2 := by norm_num [receipts]
