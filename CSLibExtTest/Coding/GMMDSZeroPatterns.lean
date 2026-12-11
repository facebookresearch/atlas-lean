/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.GMMDSZeroPatterns
import Mathlib.Data.Fintype.Powerset

open Cslib.CodingTheory.GMMDS

-- Each row may have one forced zero, provided the two zeros are distinct.
example : IsAdmissible (fun i : Fin 2 ↦ ({i} : Finset (Fin 2))) := by
  unfold IsAdmissible
  decide +kernel

-- The singleton-row conditions pass, but the pair cannot share a forced zero.
example : ¬ IsAdmissible (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) := by
  unfold IsAdmissible
  decide +kernel
