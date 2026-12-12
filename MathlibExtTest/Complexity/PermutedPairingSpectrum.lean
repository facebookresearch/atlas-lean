/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PermutedPairingSpectrum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (g : Finset (Fin 2) → ℝ) := (permuted_pairing_spectrum (Equiv.refl _) g).2
