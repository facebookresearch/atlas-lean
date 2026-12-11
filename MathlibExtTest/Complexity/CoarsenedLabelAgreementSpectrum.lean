/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoarsenedLabelAgreementSpectrum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → Fin 3) (q : Fin 3 → Bool) :=
  (coarsened_label_agreement_spectrum f q (-1) (by norm_num)).2.2
