/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResilientParityMonomialWitness
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {H : Finset (Fin 5)} (h : Hᶜ.Nonempty) := (resilient_parity_monomial_witness H h).2.2
