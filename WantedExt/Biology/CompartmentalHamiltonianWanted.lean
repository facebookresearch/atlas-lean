/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Domains.Biology.Epidemiology.CompartmentalHamiltonian

@[expose] public section

open scoped ContDiff

namespace WantedExt.Biology.CompartmentalHamiltonianWanted

open Domains.Biology.Epidemiology.CompartmentalHamiltonian

/-- **Compartmental models with conserved population are Hamiltonian.** For finitely many
`M = n + 1` compartments, smooth rates depending on the first `n` coordinates and satisfying
`f^M = -∑_{μ<M} f^μ` define a Poisson structure with `{x^μ, x^ν} = 0` for `μ, ν < M` and
`{x^μ, x^M} = f^μ`. Its Hamiltonian is the total population, and `{x^μ, H} = f^μ` for every `μ`.
Here `∞` means infinite differentiability, without an analyticity assumption.

The generalized SIR model is the instance `n = 2` with
`f = (-β S I + φ₁, β S I - α I + φ₂, α I - φ₁ - φ₂)` for smooth `φ₁`, `φ₂` of `(S, I)`; its
brackets are `{S, I} = 0`, `{S, R} = -β S I + φ₁`, `{I, R} = β S I - α I + φ₂`, and
`H = S + I + R`.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Proposition 2 and Corollary 1, and Proposition 1
for generalized SIR. -/
public theorem_wanted compartmental_hamiltonian (n : ℕ)
    (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (hf : ∀ μ, ContDiff ℝ ∞ (fun y => f y μ))
    (hcons : ∀ y, f y (Fin.last n) = -∑ i : Fin n, f y (Fin.castSucc i)) :
    IsPoisson (n + 1) (poissonMatrix n f) ∧
    ∀ x μ, poissonBracket (n + 1) (poissonMatrix n f) (fun y => y μ)
      (hamiltonian (n + 1)) x = f (Fin.init x) μ

end WantedExt.Biology.CompartmentalHamiltonianWanted
