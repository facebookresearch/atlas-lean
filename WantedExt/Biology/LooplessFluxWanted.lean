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

/-- An internal flux contains a loop if a nonzero vector in the kernel of the internal
stoichiometric matrix uses only active reactions, in their active directions. -/
def ContainsLoop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
    ∀ i, Real.sign (x i) = Real.sign (v i) ∨ Real.sign (x i) = 0

/-- **Soundness and completeness of loopless constraints.** For every real internal
stoichiometric matrix `A` and internal flux `v`, absence of a contained loop is equivalent
both to a metabolite-potential certificate and to a reaction-energy certificate annihilated
by `N`, whose rows span the entire kernel of `A`. Each certificate has sign opposite to the
flux on active reactions; inactive reactions impose no sign condition. No steady-state or
nonzero-flux hypothesis is required. All dimensions are finite and may be zero, and the
spanning rows of `N` need not be independent. The statement also includes the sign-pattern
alternative (Corollary 1): for every ternary pattern `d`, a conforming nonzero kernel
vector exists if and only if no metabolite potential realizes `d`.

Source: E. Noor, N. E. Lewis, R. Milo, "A proof for loop-law constraints in stoichiometric
metabolic networks", BMC Systems Biology 6 (2012), 140, Gordan's theorem, Corollaries 1–3
and equations (1)–(2), https://doi.org/10.1186/1752-0509-6-140. -/
theorem_wanted not_containsLoop_iff_certificates {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (N : Matrix (Fin k) (Fin n) ℝ)
    (hN : Submodule.span ℝ (Set.range N) = LinearMap.ker A.mulVecLin) :
    (¬ ContainsLoop A v ↔
      ∃ y : Fin m → ℝ, ∀ i, v i ≠ 0 →
        Real.sign ((Aᵀ *ᵥ y) i) = -Real.sign (v i)) ∧
    (¬ ContainsLoop A v ↔
      ∃ G : Fin n → ℝ, N *ᵥ G = 0 ∧
        ∀ i, v i ≠ 0 → Real.sign (G i) = -Real.sign (v i)) ∧
    ∀ d : Fin n → ℝ, (∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1) →
      ((∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 ∧
        ∀ i, Real.sign (x i) = d i ∨ Real.sign (x i) = 0) ↔
      ¬ ∃ y : Fin m → ℝ, ∀ i, d i ≠ 0 → Real.sign ((Aᵀ *ᵥ y) i) = d i)

end WantedExt.Biology.LooplessFluxWanted
