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
public import Domains.Biology.Dynamics.LooplessFluxNotContainsLoopIffCertificates

@[expose] public section

namespace WantedExt.Biology.LooplessFluxWanted

open Matrix

/-- **Sign-pattern alternative.** For every real matrix `A` and every ternary pattern
`d ∈ {-1, 0, 1}ⁿ`, there is `x ≠ 0` with `A x = 0` and `sign xᵢ ∈ {dᵢ, 0}` for every `i` if and
only if there is no `y` with `sign ((Aᵀ y)ᵢ) = dᵢ` for every `i` with `dᵢ ≠ 0`.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollary 1 (from Gordan's theorem),
https://doi.org/10.1186/1752-0509-6-140. -/
theorem_wanted signPattern_alternative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ d : Fin n → ℝ, (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      ((∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
        ∀ i, Real.sign (x i) = d i ∨ Real.sign (x i) = 0) ↔
      ¬ ∃ y : Fin m → ℝ, ∀ i, d i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = d i)

end WantedExt.Biology.LooplessFluxWanted
