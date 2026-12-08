/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Domains.Biology.SinglePeakSIR

/-!
# Single-peak dynamics of SIR epidemics with state-dependent contact rates

The threshold dichotomy of Alutto, Como and Fagnani for feedback SIR solutions is proved in
`Domains.Biology.SinglePeakSIR`.
-/

@[expose] public section

namespace WantedExt.Biology.SinglePeakSIRWanted

open Filter Set
open scoped Topology

/-- A normalized constant-contact SIR solution also solves the feedback equations. -/
theorem isFeedbackSolution_of_isSolution (β γ : ℝ) (x y z : ℝ → ℝ)
    (h : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 x y z) :
    IsFeedbackSolution (fun _ => β) γ x y z := by
  intro t ht
  refine ⟨?_, ?_, (h.hasDerivAt_removed t ht).hasDerivWithinAt⟩
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_susceptible t ht).hasDerivWithinAt (s := Ici 0)
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_infected t ht).hasDerivWithinAt (s := Ici 0)

end WantedExt.Biology.SinglePeakSIRWanted
