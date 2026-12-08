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

@[expose] public section

namespace WantedExt.Biology.LooplessFluxWanted

open Matrix

/-- An internal flux `v` contains a loop: `∃ x ≠ 0, A x = 0` with `sign xᵢ ∈ {sign vᵢ, 0}` for
every `i`, so that some nonzero kernel vector of the internal stoichiometric matrix `A` uses only
active reactions, in their active directions (Noor, Lewis and Milo 2012). -/
def ContainsLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
    ∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0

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

/-- **Soundness and completeness of loopless constraints.** For every real internal
stoichiometric matrix `A` and internal flux `v`, absence of a contained loop is equivalent
both to a metabolite-potential certificate and to a reaction-energy certificate annihilated
by `N`, whose rows span the entire kernel of `A`. Each certificate has sign opposite to the
flux on active reactions; inactive reactions impose no sign condition. No steady-state or
nonzero-flux hypothesis is required. All dimensions are finite and may be zero, and the
spanning rows of `N` need not be independent.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Corollaries 2–3 and equations (1)–(2),
https://doi.org/10.1186/1752-0509-6-140. -/
theorem_wanted not_containsLoop_iff_certificates {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (hN : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin) :
    (¬ ContainsLoop A v ↔
      ∃ y : Fin m → ℝ, ∀ i, v i ≠ 0 →
        Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i)) ∧
    (¬ ContainsLoop A v ↔
      ∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
        ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i))

end WantedExt.Biology.LooplessFluxWanted
