/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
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

/-- A learner is permutation invariant at every sample size. -/
def IsPermutationInvariant {Z H : Type*} (A : ∀ m : ℕ, (Fin m → Z) → H) : Prop :=
  ∀ m S (π : Equiv.Perm (Fin m)), A m (S ∘ π) = A m S

/-- The real zero-one loss of a classifier on a labelled observation. -/
noncomputable def misclassificationLoss {X Y : Type*} (f : X → Y) : X × Y → ℝ :=
  {z | f z.1 ≠ z.2}.indicator (fun _ => 1)

/-- Average the zero-one losses, testing each fit on the observation deleted from its sample. -/
noncomputable def leaveOneOutError {X Y : Type*} {n : ℕ}
    (A : (Fin n → X × Y) → X → Y) (S : Fin (n + 1) → X × Y) : ℝ :=
  (1 / (n + 1 : ℕ) : ℝ) * ∑ i, misclassificationLoss (A (i.removeNth S)) (S i)

/-- **Expected leave-one-out error.** For a permutation-invariant learner and i.i.d.
labelled observations with law `D`, the expected leave-one-out error on `n + 1` observations
is the expected population risk of the learner trained on `n` observations.

Joint measurability of the fitted zero-one loss is assumed to make the expectations
well-defined; boundedness of zero-one loss then gives integrability. With order-preserving
deletion, the identity also holds without permutation invariance.

Source: I. Aden-Ali, Y. Cherapanamjeri, A. Shetty and N. Zhivotovskiy,
*Optimal PAC Bounds without Uniform Convergence*, FOCS (2023), arXiv:2304.09167,
Section 2.2, Assumptions 2.1 and 2.3 and Remark 2.2. -/
theorem_wanted integral_leaveOneOutError_eq_integral_risk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ)
    (A : ∀ m : ℕ, (Fin m → X × Y) → X → Y) (hperm : IsPermutationInvariant A)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hmeas : Measurable fun p : (Fin n → X × Y) × (X × Y) =>
      misclassificationLoss (A n p.1) p.2) :
    (∫ S, leaveOneOutError (A n) S ∂Measure.pi (fun _ : Fin (n + 1) => D)) =
      ∫ T, risk misclassificationLoss D (A n T) ∂Measure.pi (fun _ : Fin n => D)

end CSLibExt.MachineLearning.GeneralizationBounds.LeaveOneOut
