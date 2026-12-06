/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped ContDiff

namespace WantedExt.Biology.CompartmentalHamiltonianWanted

/-- The restriction `(x^1, …, x^n)` of a full state `x = (x^1, …, x^{n+1})` of `n + 1`
compartments to its first `n` coordinates. -/
def toFirst (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x (Fin.castSucc i)

/-- The partial derivative `∂_j g(x) = d/dt g(x + t e_j)` at `t = 0`, along the coordinate line
through `x` in direction `j`, taken to be `0` where that derivative does not exist. -/
noncomputable def pderiv (M : ℕ) (g : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) (j : Fin M) : ℝ :=
  deriv (fun t : ℝ => g (Function.update x j (x j + t))) 0

/-- Fundamental brackets: zero between nondistinguished compartments, `{x^μ, x^M} = f^μ`,
extended by skew-symmetry. -/
def poissonMatrix (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ ν : Fin (n + 1)) : ℝ :=
  if ν = Fin.last n then
    (if μ = Fin.last n then 0 else f (toFirst n x) μ)
  else
    (if μ = Fin.last n then -(f (toFirst n x) ν) else 0)

/-- A bracket matrix `Π` is Poisson: `Π^{μν}(x) = -Π^{νμ}(x)` and, for all `x`, `μ`, `ν`, `ρ`, the
coordinate Jacobi identity
`∑_κ (Π^{μκ} ∂_κ Π^{νρ} + Π^{νκ} ∂_κ Π^{ρμ} + Π^{ρκ} ∂_κ Π^{μν})(x) = 0`. -/
def IsPoisson (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ) : Prop :=
  (∀ x μ ν, brack x μ ν = -brack x ν μ) ∧
    ∀ x μ ν ρ, ∑ κ : Fin M, (brack x μ κ * pderiv M (fun y => brack y ν ρ) x κ +
      brack x ν κ * pderiv M (fun y => brack y ρ μ) x κ +
      brack x ρ κ * pderiv M (fun y => brack y μ ν) x κ) = 0

/-- The induced bracket of observables, `∑_{μν} ∂_μ g · Π^{μν} · ∂_ν h`. -/
noncomputable def poissonBracket (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ)
    (g h : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, ∑ ν : Fin M, pderiv M g x μ * brack x μ ν * pderiv M h x ν

/-- The total population `H(x) = ∑_μ x^μ`. -/
def hamiltonian (M : ℕ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, x μ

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
      (hamiltonian (n + 1)) x = f (toFirst n x) μ

end WantedExt.Biology.CompartmentalHamiltonianWanted
