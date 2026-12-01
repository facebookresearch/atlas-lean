/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_IsCyclotomicExtension_Rat_seven_pid.lean` (statement only;
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_IsCyclotomicExtension_Rat_seven_pid.lean):
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Anthropic (project attribution in `formalization.yaml`; no per-file author list).
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import MathlibExt.NumberTheory.Cyclotomic.SevenPid
import Batteries.Util.ProofWanted

/-! # The ring of integers in the seventh cyclotomic field -/

@[expose] public section

open scoped NumberField

namespace IsCyclotomicExtension.Rat

end IsCyclotomicExtension.Rat
