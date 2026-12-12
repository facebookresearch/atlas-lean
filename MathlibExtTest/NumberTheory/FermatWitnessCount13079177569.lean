/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatWitnessCount13079177569

open MetaMathlibExt

example : ¬1297 ^ (13079177569 - 1) ≡ 1 [MOD 13079177569] := by
  apply (fermat_witness_count_13079177569.2.2.1 1297).mpr
  decide +kernel
