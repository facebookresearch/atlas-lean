/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials

/-!
# Poisson brackets of compartmental models

The fundamental bracket matrix of a compartmental model with a distinguished last compartment,
the coordinate Poisson condition, the induced bracket of observables, and the total population.

Source: A. Ballesteros, A. Blasco and I. Gutierrez-Sagredo, "Hamiltonian structure of
compartmental epidemiological models", Physica D 413 (2020), 132656,
https://doi.org/10.1016/j.physd.2020.132656, Section 3 (Proposition 2, eqs. (30)–(33)) and the
Appendix (eqs. (82)–(85)).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CompartmentalHamiltonian

open MetaMathlibExt (partialDeriv)

/-- Fundamental brackets of `M = n + 1` compartments, the last coordinate `x^M` (index
`Fin.last n`) being the distinguished one: zero between nondistinguished compartments,
`{x^μ, x^M} = f^μ(x^1, …, x^n)` with the rates evaluated at the first `n` coordinates, and
extended by skew-symmetry. -/
def poissonMatrix (n : ℕ) (f : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (μ ν : Fin (n + 1)) : ℝ :=
  if ν = Fin.last n then
    (if μ = Fin.last n then 0 else f (Fin.init x) μ)
  else
    (if μ = Fin.last n then -(f (Fin.init x) ν) else 0)

/-- A bracket matrix `Π` is Poisson: `Π^{μν}(x) = -Π^{νμ}(x)` and, for all `x`, `μ`, `ν`, `ρ`, the
coordinate Jacobi identity
`∑_κ (Π^{μκ} ∂_κ Π^{νρ} + Π^{νκ} ∂_κ Π^{ρμ} + Π^{ρκ} ∂_κ Π^{μν})(x) = 0`, where `∂_κ` is the
partial derivative in coordinate `κ`, taken to be `0` where it does not exist. -/
def IsPoisson (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ) : Prop :=
  (∀ x μ ν, brack x μ ν = -brack x ν μ) ∧
    ∀ x μ ν ρ, ∑ κ : Fin M, (brack x μ κ * partialDeriv (fun y => brack y ν ρ) κ x +
      brack x ν κ * partialDeriv (fun y => brack y ρ μ) κ x +
      brack x ρ κ * partialDeriv (fun y => brack y μ ν) κ x) = 0

/-- The induced bracket of observables, `∑_{μν} ∂_μ g · Π^{μν} · ∂_ν h`, where `∂_μ` is the
partial derivative in coordinate `μ`, taken to be `0` where it does not exist. -/
noncomputable def poissonBracket (M : ℕ) (brack : (Fin M → ℝ) → Fin M → Fin M → ℝ)
    (g h : (Fin M → ℝ) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, ∑ ν : Fin M, partialDeriv g μ x * brack x μ ν * partialDeriv h ν x

/-- The total population `H(x) = ∑_μ x^μ`. -/
def hamiltonian (M : ℕ) (x : Fin M → ℝ) : ℝ :=
  ∑ μ : Fin M, x μ

end Domains.Biology.Epidemiology.CompartmentalHamiltonian
