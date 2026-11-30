/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Fourier.BooleanCubeDegree

/-!
# Unbounded signed violations of the square-root Fourier-degree bound

We use `BooleanCube`'s encoding, in which `true` represents $1$. The comparator
uses `true` for $-1$; complementing every Boolean input when reindexing preserves
both the signs of the coordinates and the uniform average.
-/

namespace BooleanCube

open scoped BigOperators

/-- **Unbounded signed violations of the square-root Fourier-degree bound.**
For every real $C>0$ there is a positive-dimensional cube and a nonconstant
sign-valued function on it whose sum of signed singleton Fourier coefficients
exceeds $C$ times the square root of its Fourier support degree.

Source: OpenAI, *Unbounded Violations of the Square-Root Degree Bound*
(September 26, 2026), p. 1, Theorem 1.1 (the signed conclusion).
-/
public theorem_wanted signed_singleton_sum_unbounded_sqrt_degree (C : ℝ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : BoolCube n → ℝ,
      (∀ x, f x = -1 ∨ f x = 1) ∧ (∃ x y, f x ≠ f y) ∧
        C * Real.sqrt (fourierSupportDegree n f : ℝ) <
          ∑ i : Fin n, boolFourierCoeff n f {i}

end BooleanCube
