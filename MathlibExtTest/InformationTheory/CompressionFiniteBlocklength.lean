/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.CompressionFiniteBlocklength

open InformationTheory

-- Even a point mass on the threshold is treated with the textbook's non-strict upper tail.
example (p : PMF Bool) := compression_finite_blocklength p 0 (by norm_num : (0 : ℝ) < 1)
