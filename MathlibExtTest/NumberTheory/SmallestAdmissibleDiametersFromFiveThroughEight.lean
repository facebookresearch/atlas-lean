/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallestAdmissibleDiametersFromFiveThroughEight

import Mathlib

open Finset

example (s : Finset ℤ) (u v : ℤ) (hu : u ∈ s) (hv : v ∈ s) (h : s ⊆ Icc u v)
    (hc : s.card = 6) (ha : MetaMathlibExt.IsAdmissibleFinset s) : 16 ≤ v - u :=
  ((MetaMathlibExt.smallest_admissible_diameters_from_five_through_eight (1 : Fin 4)).2.2.2
    s u v hu hv h hc ha).1
