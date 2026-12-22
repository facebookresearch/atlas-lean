/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePairIncidencesInSixTranslatedForms

import Mathlib

open Finset MathlibExt.NumberTheory.GPYMaynard

example :
    (∑ n ∈ Ico 1000 2000, (primeShiftCount {0, 4, 6, 10, 12, 16} n).choose 2) = 564 :=
  MetaMathlibExt.prime_pair_incidences_in_six_translated_forms.2.2.2.2.2.2
