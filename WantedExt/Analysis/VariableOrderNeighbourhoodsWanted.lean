/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.PDE.PoissonDirichlet

@[expose] public section

namespace MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted

open scoped ContDiff Topology
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

/-- A positive continuous radius on the open set, continuously extended by zero. -/
def IsAdmissibleRadius {r : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (ε : EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  Continuous ε ∧ (∀ x ∈ Ω, 0 < ε x) ∧ ∀ x ∉ Ω, ε x = 0

/-- The mixed partial derivative for a multi-index, evaluated on repeated coordinate vectors. -/
noncomputable def mixedPartial {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : Fin r → ℕ) (f : EuclideanSpace ℝ (Fin r) → F) :
    EuclideanSpace ℝ (Fin r) → F :=
  let directions := (List.finRange r).flatMap (fun i => List.replicate (α i) i)
  fun x => iteratedFDeriv ℝ directions.length f x
    (fun j => EuclideanSpace.single (directions.get j) (1 : ℝ))

/-- The ball testing partial derivatives through the point-dependent order `1 / ε x`. For test
functions `f` and `g` on `Ω`, `g` lies in `variableOrderBall Ω f ε` exactly when, for every
`x ∈ Ω` and every multi-index `α` of total order `∑ i, α i ≤ 1 / ε x`, the norm of the mixed
partial derivative `mixedPartial α (g - f)` at `x` is strictly less than `ε x`. -/
noncomputable def variableOrderBall {r : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : TestFunction Ω F ⊤) (ε : EuclideanSpace ℝ (Fin r) → ℝ) :
    Set (TestFunction Ω F ⊤) :=
  {g | ∀ x ∈ Ω, ∀ α : Fin r → ℕ, (∑ i, α i : ℕ) ≤ (1 / ε x : ℝ) →
    ‖mixedPartial α (fun y => g y - f y) x‖ < ε x}

/-- Bundle the prerequisite predicate using Mathlib's test-function space. -/
def ofIsTestFunctionOn {r : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : EuclideanSpace ℝ (Fin r) → ℝ) (hf : IsTestFunctionOn Ω f) :
    TestFunction Ω ℝ ⊤ :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

/-- **Variable-order neighbourhoods in the space of test functions.** Let `Ω` be a nonempty
open subset of real Euclidean space of dimension `r ≥ 1`. For real- or complex-valued smooth
functions with compact closed support contained in `Ω`, the balls `variableOrderBall f ε`,
where `ε` is positive on `Ω` and has a continuous zero extension, form an open neighbourhood
basis at every `f` for the canonical LF topology. This is the finest locally convex vector
topology over `ℝ` making all compact-support step inclusions continuous; each step carries
uniform convergence of every partial derivative.

The multi-index cutoff is point-dependent, includes order zero, and the bounds are strict.
In `mixedPartial`, each coordinate vector occurs `α i` times, so the derivative order is
`∑ i, α i`. Smoothness is infinite differentiability, not analyticity. Real test functions
are bundled from `IsTestFunctionOn`; the complex case uses the same canonical real LF topology.

See Frédéric Paulin, *Topologie, analyse et calcul différentiel* (ENS, 2008–09), §1.4,
Example (2) and Proposition 1.5; §2.2, Examples 3.2–3.3 and Proposition 2.2; and §2.5,
Propositions 2.11 and 2.13. -/
theorem_wanted variableOrder_open_neighbourhood_basis
    (r : ℕ) (hr : 1 ≤ r)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin r))).Nonempty) :
    (∀ (f : EuclideanSpace ℝ (Fin r) → ℝ) (hf : IsTestFunctionOn Ω f),
      (𝓝 (ofIsTestFunctionOn Ω f hf)).HasBasis (IsAdmissibleRadius Ω)
        (variableOrderBall Ω (ofIsTestFunctionOn Ω f hf)) ∧
      ∀ ε, IsAdmissibleRadius Ω ε →
        IsOpen (variableOrderBall Ω (ofIsTestFunctionOn Ω f hf) ε)) ∧
    (∀ f : TestFunction Ω ℂ ⊤,
      (𝓝 f).HasBasis (IsAdmissibleRadius Ω) (variableOrderBall Ω f) ∧
      ∀ ε, IsAdmissibleRadius Ω ε → IsOpen (variableOrderBall Ω f ε))

end MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted
