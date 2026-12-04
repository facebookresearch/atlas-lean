/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiCanonical
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- This is the common Q from the series for the pricing constant C*: it is not C* itself.
example : AnonymousPricingConstant.Q alaeiThreshold = 1 := Q_alaeiThreshold
example : alaeiRho = 1 + AnonymousPricingConstant.R alaeiThreshold :=
  alaeiRho_eq one_lt_alaeiThreshold Q_alaeiThreshold
