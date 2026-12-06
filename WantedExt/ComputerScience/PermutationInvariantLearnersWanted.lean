/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Permutation-invariant learners and leave-one-out error

The expected leave-one-out error equals the expected population risk after training
on one fewer observation.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut

open Cslib.MachineLearning.PACLearning (zeroOneLoss)

/-- A learner `A` is permutation invariant if, for every sample size, every sample `S`, and every
permutation `π` of its indices, `A(S ∘ π) = A(S)`. -/
def IsPermutationInvariant {Z H : Type*} (A : ∀ m : ℕ, (Fin m → Z) → H) : Prop :=
  ∀ m S (π : Equiv.Perm (Fin m)), A m (S ∘ π) = A m S

/-- Average the zero-one losses, testing each fit on the observation deleted from its sample. -/
noncomputable def leaveOneOutError {X Y : Type*} {n : ℕ}
    (A : (Fin n → X × Y) → X → Y) (S : Fin (n + 1) → X × Y) : ℝ :=
  (1 / (n + 1 : ℕ) : ℝ) * ∑ i, zeroOneLoss (A (i.removeNth S)) (S i)

/-- **Expected leave-one-out error.** For a permutation-invariant learner and i.i.d.
labelled observations with law `D`, the expected leave-one-out error on `n + 1` observations
is the expected population risk of the learner trained on `n` observations.

Joint measurability of the fitted zero-one loss is assumed to make the expectations
well-defined; boundedness of zero-one loss then gives integrability.

Source: I. Aden-Ali, Y. Cherapanamjeri, A. Shetty and N. Zhivotovskiy,
*Optimal PAC Bounds without Uniform Convergence*, FOCS (2023), arXiv:2304.09167,
Section 2.2, Assumptions 2.1 and 2.3. Remark 2.2, Eq. (1), gives the related upper bound
`M_{n+1}/(n+1)` on the expected risk, not this equality. -/
theorem_wanted integral_leaveOneOutError_eq_integral_risk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ)
    (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y) (hperm : IsPermutationInvariant A)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      zeroOneLoss (A n p.1) p.2) :
    (∫ S, leaveOneOutError (A n) S ∂Measure.pi (fun _ : Fin (n + 1) => D)) =
      ∫ T, risk zeroOneLoss D (A n T) ∂Measure.pi (fun _ : Fin n => D)

end CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut
