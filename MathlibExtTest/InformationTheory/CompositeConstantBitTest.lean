/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CompositeConstantBitTest

open InformationTheory

-- For three fair bits the constant-word rule has total risk 1/4.
example := (composite_constant_bit_test 3 (by decide)).2.1.trans (by norm_num : (2:ℝ)/2^3 = 1/4)
