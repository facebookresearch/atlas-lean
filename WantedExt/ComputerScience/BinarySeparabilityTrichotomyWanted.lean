/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separability trichotomy for binary data

Let `d ≥ 1` and `n ≥ 1`. For `n` observations with features spanning `ℝ ^ d` and labels in
`{−1, +1}`, exactly one of complete linear separability, quasi-complete separation, and strict
overlap holds.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Cslib.MachineLearning.BinarySeparability

/-- The signed feature vector `z i = (y i) • x i`. -/
def signedVec (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (y i) • (x i)

/-- Complete linear separability: some weight vector gives every example a
strictly positive signed margin. -/
def IsCompletelySeparable (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ∃ w, ∀ i, 0 < (y i) * ⟪w, x i⟫_ℝ

/-- Quasi-complete separation: the dataset is not completely linearly separable,
yet some nonzero weight vector gives every example a nonnegative signed margin. -/
def IsQuasiSeparated (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ¬ IsCompletelySeparable d n x y ∧ ∃ w ≠ 0, ∀ i, 0 ≤ (y i) * ⟪w, x i⟫_ℝ

/-- Strict overlap: every nonzero weight vector gives some example a strictly
negative signed margin. -/
def HasStrictOverlap (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ∀ w ≠ 0, ∃ i, (y i) * ⟪w, x i⟫_ℝ < 0

/-- **Separability trichotomy for binary data.** Let `d ≥ 1` and `n ≥ 1`. For `n` observations with
features spanning `ℝ ^ d` and labels in `{−1, +1}`, exactly one of complete linear separability,
quasi-complete separation, and strict overlap holds.
Moreover, strict overlap holds if and only if the origin lies in the interior of
the convex hull of the signed feature vectors `z i = (y i) • x i`.

The statement assumes that the feature vectors span the ambient space.

Source: A. Albert and J. A. Anderson, “On the existence of maximum likelihood estimates in logistic
regression models”, Biometrika 71(1) (1984), 1–10, Section 2 (background on logistic separation),
https://doi.org/10.1093/biomet/71.1.1

Source: Z. Ji and M. Telgarsky, “The implicit bias of gradient descent on nonseparable data”,
COLT 2019, PMLR 99, 1772–1798, Section 2 (signed margins and the separable-data decomposition),
https://proceedings.mlr.press/v99/ji19a.html -/
theorem_wanted binary_separability_trichotomy
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤) :
    ((IsCompletelySeparable d n x y ∧
        ¬ IsQuasiSeparated d n x y ∧ ¬ HasStrictOverlap d n x y) ∨
      (¬ IsCompletelySeparable d n x y ∧
        IsQuasiSeparated d n x y ∧ ¬ HasStrictOverlap d n x y) ∨
      (¬ IsCompletelySeparable d n x y ∧
        ¬ IsQuasiSeparated d n x y ∧ HasStrictOverlap d n x y)) ∧
    (HasStrictOverlap d n x y ↔
      0 ∈ interior (convexHull ℝ (Set.range (signedVec d n x y))))

end Cslib.MachineLearning.BinarySeparability
