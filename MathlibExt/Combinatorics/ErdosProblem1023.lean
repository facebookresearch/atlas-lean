/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1023.lean` (google-deepmind/formal-conjectures at commit
d84b4526a3216805f21a76456e93d47badb13a00, the statement of `thetaBound`, there
`erdos_1023.variants.erdos_kleitman`):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Data.Finset.SubfamilyUnionFree
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.ErdosProblem1023ExactAsymptoticHolds

/-!
# Theta bound for Erdős Problem 1023

`thetaBound` states that `F` is `Θ`-equivalent to `2 ^ n / √n`.
`thetaBound_holds` proves it from the exact asymptotic `exactAsymptotic_holds`:
asymptotic equivalence yields a `Θ`-bound, and the positive constant is absorbed
into the `Θ`.

Source record `FC-ErdosProblem1023`, ported from FormalConjectures `ErdosProblems/1023.lean`.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1023Wanted

/-- The Theta bound for `F` (established). -/
def thetaBound : Prop :=
  (fun n : ℕ => (F n : ℝ)) =Θ[atTop]
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ))

/-- **Theta Bound holds.** -/
public theorem thetaBound_holds : thetaBound := by
  obtain ⟨c, hc, h⟩ := exactAsymptotic_holds
  have h2 : (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) =Θ[atTop]
      (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) := by
    have heq : (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ))
        =ᶠ[atTop] fun n : ℕ => c * ((2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) := by
      filter_upwards with n
      ring
    exact heq.isTheta.trans
      ((Asymptotics.isTheta_const_mul_left hc.ne').mpr (Asymptotics.isTheta_refl _ _))
  exact h.isTheta.trans h2

end MathlibExt.Combinatorics.ErdosProblem1023Wanted
