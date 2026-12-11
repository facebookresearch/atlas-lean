/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityCorrelationHistogram
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (parity_correlation_histogram (n := 2) {0}).1 2 (by decide)
