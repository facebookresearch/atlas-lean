/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SubsetSilenceRateInverse
import Mathlib.Tactic

open Finset Real InformationTheory

-- With two labeled sensors, any two candidate rate families that fit the same
-- silence table must even agree on the simultaneous two-sensor shock rate.
example (P : Finset Bool → ℝ) (pos : ∀ s,0<P s) (norm : P univ=1)
    (a b : Finset Bool → ℝ) (ea : a ∅=0) (eb : b ∅=0) :
    let A := fun (z : Finset Bool → ℝ) (s : Finset Bool) => ∑ t ∈ s.powerset,z t
    (∀ s,exp (A a s-A a univ)=P s) → (∀ s,exp (A b s-A b univ)=P s) → a univ=b univ := by
  intro A fitA fitB
  have cert := (subset_silence_rate_inverse P pos norm).2.2.1
  exact congrFun (((cert a ea).mp fitA).trans ((cert b eb).mp fitB).symm) univ
