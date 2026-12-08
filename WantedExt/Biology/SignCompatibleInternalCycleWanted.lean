/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Domains.Biology.LooplessFluxNotContainsLoopIffCertificates

@[expose] public section

namespace WantedExt.Biology.SignCompatibleInternalCycleWanted

open Matrix
open WantedExt.Biology.LooplessFluxWanted (ContainsLoop)

/-- **Loops of an internal flux scale and depend only on its sign vector.** For the internal
stoichiometric matrix `A` and an internal flux `v`, every positive multiple `c • x` of a loop
`x` of `v` (a nonzero kernel vector `A *ᵥ x = 0` with `Real.sign (x i)` equal to
`Real.sign (v i)` or `0` for every `i`) is again a loop of `v`, and whether `v` contains a loop
depends only on its sign vector: if `Real.sign (v i) = Real.sign (w i)` for every `i`, then
`ContainsLoop A v ↔ ContainsLoop A w`.

Sources: D. De Martino, F. Capuani, M. Mori, A. De Martino and E. Marinari, "Counting and correcting
thermodynamically infeasible flux cycles in genome-scale metabolic networks", Metabolites 3 (2013),
946–966, Section 1, Equation (3), and Section 2.2.4, Figure 2 and Equations (8)–(11),
doi:10.3390/metabo3040946. The source gives the loop criterion on active internal reactions; it does
not state the positive-scaling and equal-sign-vector conclusions for arbitrary finite real matrices
and flux vectors in this form. -/
theorem_wanted containsLoop_smul_and_sign_invariance {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    (∀ (c : ℝ) (x : Fin n → ℝ), 0 < c →
      x ≠ 0 → A *ᵥ x = 0 → (∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0) →
        c • x ≠ 0 ∧ A *ᵥ (c • x) = 0 ∧
          ∀ i, Real.sign ((c • x) i) = Real.sign (v i) ∨ Real.sign ((c • x) i) = 0) ∧
    (∀ w : Fin n → ℝ, (∀ i, Real.sign (v i) = Real.sign (w i)) →
      (ContainsLoop A v ↔ ContainsLoop A w))

end WantedExt.Biology.SignCompatibleInternalCycleWanted
