/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.Analysis.Fourier.BooleanCube

/-!
# Unbounded signed violations of the square-root Fourier-degree bound

We use `BooleanCube`'s encoding, in which `true` represents $1$. The comparator
uses `true` for $-1$; complementing every Boolean input when reindexing preserves
both the signs of the coordinates and the uniform average.
-/

namespace BooleanCube

open scoped BigOperators

/-- **Fourier support degree.** The maximum cardinality of a set with a nonzero
Fourier coefficient, with value zero when the support is empty. -/
@[expose] public noncomputable def fourierSupportDegree (n : ℕ) (f : BoolCube n → ℝ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => boolFourierCoeff n f S ≠ 0)).sup Finset.card

/-- **Fourier support degree and degree bounds.** The support maximum is at
most $d$ exactly when every Fourier coefficient on more than $d$ coordinates
vanishes. -/
public theorem fourierSupportDegree_le_iff (n : ℕ) (f : BoolCube n → ℝ) (d : ℕ) :
    fourierSupportDegree n f ≤ d ↔ MultilinearDegreeLE n f d := by
  classical
  constructor
  · intro h S hS
    by_contra hn
    have hmem : S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun U => boolFourierCoeff n f U ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hcard : S.card ≤ fourierSupportDegree n f := Finset.le_sup (f := Finset.card) hmem
    exact (not_lt_of_ge (hcard.trans h)) hS
  · intro h
    unfold fourierSupportDegree
    apply Finset.sup_le
    intro S hS
    exact le_of_not_gt fun hlt => (Finset.mem_filter.mp hS).2 (h S hlt)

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
