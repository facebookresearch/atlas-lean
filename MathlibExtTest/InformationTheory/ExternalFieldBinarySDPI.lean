/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExternalFieldBinarySDPI

open InformationTheory Set

-- Reweight output one threefold and compare a pure input with a biased reference.
example := external_field_binary_sdpi (d := 1 / 4) (u := 1) (v := 3)
  (by constructor <;> norm_num) (by norm_num) (by norm_num)
  1 (by constructor <;> norm_num) (1 / 3) (by constructor <;> norm_num)
