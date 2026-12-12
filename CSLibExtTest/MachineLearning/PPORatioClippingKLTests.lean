/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PPORatioClippingKL
import Mathlib.Tactic.NormNum

/-!
# Tests for ratio clipping and the KL divergence

The hypotheses of `iSup_klDiv_clipSet_eq_top` hold for the policy classes indexed by themselves:

- the probability vectors with positive entries on three actions, with the uniform vector as the
  old policy;
- the Gaussian distributions on $\mathbb R^1$ with positive definite covariance, with the standard
  Gaussian as the old policy.

For the clipping parameter $\epsilon = 1/5$ the theorem then gives an infinite supremum of the
divergence over the clipping set in both cases, a finite divergence at every positive vector, and
a vector with ratio $1$ and infinite divergence.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.PPORatioClippingKLTests

open Cslib.MachineLearning.PPO InformationTheory ProbabilityTheory MeasureTheory

/-- The probability vectors with positive entries on three actions. -/
abbrev PositiveVector : Type := {q : PMF (Fin 3) // ∀ b, q b ≠ 0}

/-- The uniform vector on three actions, with positive entries. -/
noncomputable def uniformVector : PositiveVector :=
  ⟨PMF.ofFintype (fun _ => (3 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)), fun b => by simp⟩

/-- The positive vectors are the values of their own parametrization. -/
theorem range_positiveVector :
    Set.range (fun θ : PositiveVector => (fun θ (_ : Unit) => θ.1) θ ()) =
      {q : PMF (Fin 3) | ∀ b, q b ≠ 0} := by
  ext q
  constructor
  · rintro ⟨θ, rfl⟩
    exact θ.2
  · intro hq
    exact ⟨⟨q, hq⟩, rfl⟩

/-- The pairs of a mean and a positive definite covariance on $\mathbb R^1$. -/
abbrev GaussianParameter : Type :=
  {p : EuclideanSpace ℝ (Fin 1) × Matrix (Fin 1) (Fin 1) ℝ // p.2.PosDef}

/-- The standard Gaussian on $\mathbb R^1$. -/
noncomputable def standardParameter : GaussianParameter :=
  ⟨((0 : EuclideanSpace ℝ (Fin 1)), (1 : Matrix (Fin 1) (Fin 1) ℝ)), Matrix.PosDef.one⟩

/-- The Gaussian parameters are the values of their own parametrization. -/
theorem range_gaussianParameter :
    Set.range (fun θ : GaussianParameter =>
        ((fun θ (_ : Unit) => θ.1.1) θ (), (fun θ (_ : Unit) => θ.1.2) θ ())) =
      {p : EuclideanSpace ℝ (Fin 1) × Matrix (Fin 1) (Fin 1) ℝ | p.2.PosDef} := by
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    exact θ.2
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

/-- For the positive vectors and $\epsilon = 1/5$, the supremum of the divergence over the
clipping set is infinite. -/
example : (⨆ θ ∈ clipSet (fun (θ : PositiveVector) (_ : Unit) b => (θ.1 b).toReal)
      uniformVector (fun _ : Unit => ()) (fun _ => (0 : Fin 3)) () (1 / 5),
    klDiv uniformVector.1.toMeasure θ.1.toMeasure) = ⊤ := by
  have h := iSup_klDiv_clipSet_eq_top (A := Fin 3) (by simp)
    (fun (θ : PositiveVector) (_ : Unit) => θ.1) uniformVector (fun _ : Unit => ())
    (fun _ => (0 : Fin 3)) () range_positiveVector
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.1)
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.2) standardParameter (fun _ : Unit => ())
    (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) () range_gaussianParameter (ε := 1 / 5)
    (by norm_num)
  exact h.1.1

/-- Every positive vector has a finite divergence from the uniform one. -/
example : ∀ θ : PositiveVector, klDiv uniformVector.1.toMeasure θ.1.toMeasure ≠ ⊤ := by
  have h := iSup_klDiv_clipSet_eq_top (A := Fin 3) (by simp)
    (fun (θ : PositiveVector) (_ : Unit) => θ.1) uniformVector (fun _ : Unit => ())
    (fun _ => (0 : Fin 3)) () range_positiveVector
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.1)
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.2) standardParameter (fun _ : Unit => ())
    (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) () range_gaussianParameter (ε := 1 / 5)
    (by norm_num)
  exact h.1.2.1

/-- A vector with ratio $1$ and a zero entry has an infinite divergence. -/
example : ∃ q : PMF (Fin 3), q 0 = uniformVector.1 0 ∧ (∃ b, b ≠ 0 ∧ q b = 0) ∧
    klDiv uniformVector.1.toMeasure q.toMeasure = ⊤ := by
  have h := iSup_klDiv_clipSet_eq_top (A := Fin 3) (by simp)
    (fun (θ : PositiveVector) (_ : Unit) => θ.1) uniformVector (fun _ : Unit => ())
    (fun _ => (0 : Fin 3)) () range_positiveVector
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.1)
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.2) standardParameter (fun _ : Unit => ())
    (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) () range_gaussianParameter (ε := 1 / 5)
    (by norm_num)
  exact h.1.2.2

/-- For the Gaussian distributions on $\mathbb R^1$ and $\epsilon = 1/5$, the supremum of the
divergence over the clipping set is infinite. -/
example : (⨆ θ ∈ clipSet (fun (θ : GaussianParameter) (_ : Unit) y =>
      MetaMathlibExt.multivariateGaussianPDFReal θ.1.1 θ.1.2 y) standardParameter
      (fun _ : Unit => ()) (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) () (1 / 5),
    klDiv (multivariateGaussian standardParameter.1.1 standardParameter.1.2)
      (multivariateGaussian θ.1.1 θ.1.2)) = ⊤ := by
  have h := iSup_klDiv_clipSet_eq_top (A := Fin 3) (by simp)
    (fun (θ : PositiveVector) (_ : Unit) => θ.1) uniformVector (fun _ : Unit => ())
    (fun _ => (0 : Fin 3)) () range_positiveVector
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.1)
    (fun (θ : GaussianParameter) (_ : Unit) => θ.1.2) standardParameter (fun _ : Unit => ())
    (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) () range_gaussianParameter (ε := 1 / 5)
    (by norm_num)
  exact h.2

end CSLibExtTest.MachineLearning.PPORatioClippingKLTests
