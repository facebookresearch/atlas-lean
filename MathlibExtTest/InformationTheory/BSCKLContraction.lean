/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BSCKLContraction

open InformationTheory Set

-- A quarter flip gives a sharp coefficient one quarter; one eighth cannot suffice.
example := (bsc_kl_contraction (d := 1/4) (by constructor <;> norm_num) (1/4)).mpr (by norm_num)
example := mt (bsc_kl_contraction (d := 1/4) (by constructor <;> norm_num) (1/8)).mp (by norm_num)
