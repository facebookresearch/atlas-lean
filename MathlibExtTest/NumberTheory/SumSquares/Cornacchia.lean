/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.Cornacchia

example : SumSquares.cornacchiaTwoSquares 97 22 = (9, 4) := by decide +kernel
example : SumSquares.cornacchiaTwoSquares 65 8 = (8, 1) := by decide +kernel
