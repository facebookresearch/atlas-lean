/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Domains.Biology.Dynamics.SystemsBiology

/-!
# Conservation laws make the full metabolic Jacobian singular

At every state where the rate laws are differentiable, a nonzero conservation
relation annihilates the full Jacobian `N ε'`, which is therefore singular, so no
regular steady state exists.
-/

@[expose] public section

namespace WantedExt.Biology.ConservationFullJacobianWanted

open scoped Matrix
open MathlibExt.Biology.Dynamics.SystemsBiology

/-- The unscaled elasticity matrix `ε'(e, s)` with entries
`ε' i m = e i * ∂(f i)/∂sₘ`: the enzyme level times the partial derivative of the
`i`-th rate law along the `m`-th coordinate. The full Jacobian of the vector field
`s ↦ N *ᵥ flux f e s` at `s` is the square matrix `N * ε'(e, s)`. -/
noncomputable def unscaledElasticity {M R : Type*} [DecidableEq M]
    (f : R → (M → ℝ) → ℝ) (e : R → ℝ) (s : M → ℝ) : Matrix R M ℝ :=
  fun i m => e i * fderiv ℝ (f i) s (Pi.single m 1)

/-- **Conservation laws make the full Jacobian singular.** Let `M` and `R` be finite
and `N : Matrix M R ℝ` a stoichiometric matrix with `rank N < |M|`, equivalently
with some nonzero conservation relation `ℓ : M → ℝ` satisfying `ℓ ᵥ* N = 0`
(taken as the hypothesis). Let `f i : (M → ℝ) → ℝ` be rate laws with fluxes
`v i = e i * f i s` (`flux`). Then for every `e : R → ℝ` and every `s` at which all
`f i` are differentiable, the square full Jacobian `N * ε'(e, s)` has its image in
the image of `N` — stated both pointwise
(`∀ δ, ∃ w, (N * ε') *ᵥ δ = N *ᵥ w`) and as a range inclusion
(`LinearMap.range (N * ε').mulVecLin ≤ LinearMap.range N.mulVecLin`) —, every
conservation relation annihilates it (`ℓ ᵥ* (N * ε') = 0`), and it is singular
(`Matrix.det (N * ε') = 0`). Consequently no map `σ : (R → ℝ) → M → ℝ` is a
regular steady state (`IsRegularSteadyState`) at any `e₀`, since the required
injectivity of `δ ↦ N *ᵥ (e₀ ⊙ f'(σ e₀) δ)` fails. Finiteness is the page's
hypothesis; the `DecidableEq` instances are the standard Lean requirements for
`Matrix.det` and coordinate partials.

Source: E. Feliu and C. Wiuf, "Preclusion of switch behavior in networks with
mass-action kinetics", Applied Mathematics and Computation 219 (2012), 1449–1467,
Lemma 4.5 (conservation vectors annihilate the Jacobian) and Remark 4.15 (the result
also holds for general differentiable kinetics),
https://web.math.ku.dk/~pbx512/journalWiuf/applMathComput219.pdf, applied to the
vector field `s ↦ N *ᵥ flux f e s` with `e` fixed; K. Smallbone, E. Simeonidis,
N. Swainston and P. Mendes, "Towards a genome-scale kinetic model of cellular
metabolism", BMC Systems Biology 4 (2010), article 6, Methods, "Control analysis",
Equation (6), https://doi.org/10.1186/1752-0509-4-6. -/
public theorem_wanted conservation_fullJacobian_singular :
    ∀ {M R : Type*} [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
      (N : Matrix M R ℝ) (f : R → (M → ℝ) → ℝ),
      (∃ ℓ : M → ℝ, ℓ ≠ 0 ∧ ℓ ᵥ* N = 0) →
      (∀ (e : R → ℝ) (s : M → ℝ), (∀ i, DifferentiableAt ℝ (f i) s) →
        ∀ ℓ : M → ℝ, ℓ ᵥ* N = 0 →
          (∀ δ : M → ℝ, ∃ w : R → ℝ,
            (N * unscaledElasticity f e s) *ᵥ δ = N *ᵥ w) ∧
          LinearMap.range (N * unscaledElasticity f e s).mulVecLin ≤
            LinearMap.range N.mulVecLin ∧
          ℓ ᵥ* (N * unscaledElasticity f e s) = 0 ∧
          Matrix.det (N * unscaledElasticity f e s) = 0) ∧
      ∀ (σ : (R → ℝ) → M → ℝ) (e₀ : R → ℝ), ¬ IsRegularSteadyState N f σ e₀

end WantedExt.Biology.ConservationFullJacobianWanted
