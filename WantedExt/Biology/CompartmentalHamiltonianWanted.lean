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
public import Domains.Biology.Epidemiology.SIR

@[expose] public section

open scoped ContDiff

namespace WantedExt.Biology.CompartmentalHamiltonianWanted

/-- Restriction of a full `n + 1`-compartment state to the first `n` compartments. -/
def toFirst (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x (Fin.castSucc i)

/-- Partial derivative along the coordinate line through `x` in direction `j`. -/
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

/-- Skew-symmetry and the coordinate Jacobi identity for a bracket matrix. -/
def IsPoisson (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ) : Prop :=
  (∀ x μ ν, brack x μ ν = -brack x ν μ) ∧
    ∀ x μ ν ρ, ∑ κ : Fin M, (brack x μ κ * pderiv M (fun y => brack y ν ρ) x κ +
      brack x ν κ * pderiv M (fun y => brack y ρ μ) x κ +
      brack x ρ κ * pderiv M (fun y => brack y μ ν) x κ) = 0

/-- The induced bracket of observables, `∑_{μν} ∂_μ g · Π^{μν} · ∂_ν h`. -/
noncomputable def poissonBracket (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ)
    (g h : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, ∑ ν : Fin M, pderiv M g x μ * brack x μ ν * pderiv M h x ν

/-- The Hamiltonian is the total population. -/
def hamiltonian (M : ℕ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, x μ

/-- Reconstruction on total population `N`, with the compartment `e (Fin.last n)` eliminated.
The equivalence `e` sends reordered indices to the original compartment indices. -/
def levelState (n : ℕ) (N : ℝ) (e : Equiv.Perm (Fin (n + 1)))
    (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun j => (Fin.snoc y (N - ∑ i : Fin n, y i) : Fin (n + 1) → ℝ) (e.symm j)

/-- Rates after eliminating one compartment on `H = N` and reordering it last. -/
def reducedField (n : ℕ) (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (N : ℝ) (e : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun μ => F (levelState n N e y) (e μ)

/-- Generalized SIR rates with arbitrary transfer functions `φ₁` and `φ₂`. -/
def sirField (β α : ℝ) (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-β * y 0 * y 1 + φ₁ y, β * y 0 * y 1 - α * y 1 + φ₂ y,
    α * y 1 - φ₁ y - φ₂ y]

/-- **Compartmental models with conserved population are Hamiltonian.** For finitely many
`M = n + 1` compartments, smooth rates depending on the first `n` coordinates and satisfying
`f^M = -∑_{μ<M} f^μ` define a Poisson structure with `{x^μ, x^ν} = 0` for `μ, ν < M` and
`{x^μ, x^M} = f^μ`. Its Hamiltonian is the total population, and `{x^μ, H} = f^μ` for every `μ`.
Here `∞` means infinite differentiability, without an analyticity assumption.

For any smooth full-state field conserving total population on `H = N`, use `reducedField`
to eliminate a chosen compartment and reorder it last. This is an instance of the statement:
the reduced rates are smooth and conserved, and its Hamilton equations recover the original
field on that level set. Any compartment `k` can be chosen by taking `e (Fin.last n) = k`.
The Hamiltonian remains the sum of all coordinates. The generalized SIR instance is
`n = 2`, `f = sirField β α φ₁ φ₂`, with arbitrary smooth `φ₁`, `φ₂`; its brackets are
`{S, I} = 0`, `{S, R} = -β S I + φ₁`, `{I, R} = β S I - α I + φ₂`, and `H = S + I + R`.
Population conservation for classical SIR solutions is supplied by
`MathlibExt.Biology.Epidemiology.SIR.IsSolution.total_eq`.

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
