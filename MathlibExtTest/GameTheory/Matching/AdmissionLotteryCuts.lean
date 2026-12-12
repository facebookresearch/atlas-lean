/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AdmissionLotteryCuts
import Mathlib.Tactic

open MathlibExt.GameTheory.AdmissionLotteryCuts

example : cuts 3 (fun i => decide (i=1)) = {0, 1} := by decide
