/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.KrawtchoukHermiteLimit
import Mathlib.Tactic.NormNum

open MathlibExt.InformationTheory Finset
open scoped BigOperators

example := krawtchouk_hermite_limit 3 (1/2)
