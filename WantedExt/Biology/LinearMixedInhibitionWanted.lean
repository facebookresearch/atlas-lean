/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Basic.ENNReal.Inv
public import Domains.Biology.LinearMixedInhibition

@[expose] public section

namespace WantedExt.Biology.LinearMixedInhibitionWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten
open scoped ENNReal

/-- Competitive inhibition has only a finite competitive inhibition constant. -/
def IsCompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic < ⊤ ∧ Kiu = ⊤

/-- Uncompetitive inhibition has only a finite uncompetitive inhibition constant. -/
def IsUncompetitive (Kic Kiu : ℝ≥0∞) : Prop :=
  Kic = ⊤ ∧ Kiu < ⊤

end WantedExt.Biology.LinearMixedInhibitionWanted
