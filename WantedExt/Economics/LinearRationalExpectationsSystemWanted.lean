/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

@[expose] public section

open MeasureTheory
open scoped MeasureTheory

namespace WantedExt.Economics.LinearRationalExpectationsSystemWanted

local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel _

abbrev Process (Ω : Type*) (d : ℕ) :=
  ℕ → Ω → EuclideanSpace ℝ (Fin d)

abbrev SolutionPredicate (Ω : Type*) (n₁ n₂ : ℕ) :=
  Process Ω n₁ → Process Ω n₂ → Prop

noncomputable def solutionConditions (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (n₁ n₂ k : ℕ)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (x₀ : Ω → EuclideanSpace ℝ (Fin n₁))
    (X : Process Ω n₁) (P : Process Ω n₂) : Prop :=
  Adapted ℱ X ∧
  Adapted ℱ P ∧
  (∀ t, Integrable (X t) μ) ∧
  (∀ t, Integrable (P t) μ) ∧
  (∀ t, Integrable (fun ω => ‖X t ω‖ + ‖P t ω‖) μ) ∧
  (∀ᵐ ω ∂μ, X 0 ω = x₀ ω) ∧
  (∀ᵐ ω ∂μ, ∀ t : ℕ, (μ[X (t + 1) | ℱ t]) ω = X (t + 1) ω) ∧
  (∀ᵐ ω ∂μ, ∀ t : ℕ,
    Fin.append (X (t + 1) ω) ((μ[P (t + 1) | ℱ t]) ω) =
      A.mulVec (Fin.append (X t ω) (P t ω)) + B.mulVec (z t ω))

/-- **Linear rational expectations system.** Let natural dimensions satisfy
`1 ≤ n₁ + n₂`; either endogenous block and the shock block may be empty. On a
filtered probability space, let `A` and `B` be real matrices of sizes
`(n₁ + n₂) × (n₁ + n₂)` and `(n₁ + n₂) × k`. The shock process `z` is adapted
and integrable at every time, and one deterministic real `M ≥ 0` satisfies
`Eₜ[‖zₜ₊ⱼ‖] ≤ M` almost surely simultaneously for all natural `t, j`.

The system is specified by its solution predicate and its non-explosive solution
predicate. The first holds exactly when `X` and `P` are adapted and integrable,
`X₀ = x₀`, `Eₜ[Xₜ₊₁] = Xₜ₊₁`, and
`(Xₜ₊₁, Eₜ[Pₜ₊₁]) = A(Xₜ, Pₜ) + Bzₜ` almost surely for every time.
The supplied initial state `x₀` is an integrable, time-zero measurable random
vector, including a deterministic vector as a constant function; `P₀` is not
prescribed. Concatenation orders the state coordinates before the jump coordinates.

The second predicate holds exactly for solutions with
`supₜ E₀[‖Xₜ‖ + ‖Pₜ‖] < ∞` almost surely: a finite nonnegative bound may depend
on the sample point but is uniform in time. All vector norms are Euclidean,
and vector spaces carry their Borel σ-algebras.
Integrability of the shocks, both endogenous blocks, and the sum of their norms
is explicit so conditional expectations cannot use their non-integrable default.
Stochastic equalities and bounds are almost everywhere. Neither predicate is
required to hold for any process.

Source: O. J. Blanchard and C. M. Kahn, “The Solution of Linear Difference Models
under Rational Expectations”, Econometrica 48 (1980), 1305–1311,
https://doi.org/10.2307/1912186, for the state–jump model. The two conditional
first-moment bounds above are the conventions adopted here.

Source: R. Kollmann and S. Zeugner, “Blanchard and Kahn’s (1980) Solution for a
Linear Rational Expectations Model with One State Variable and One Jump Variable:
The Correct Formula”, The Manchester School 86 (2018), 49–51, Appendix (A1),
https://doi.org/10.1111/manc.12180, for the general block equation. -/
def_wanted linearRationalExpectationsSystem (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (n₁ n₂ k : ℕ) (hn : 1 ≤ n₁ + n₂)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (hz : Adapted ℱ z)
    (hz_integrable : ∀ t, Integrable (z t) μ)
    (hz_norm_integrable : ∀ t, Integrable (fun ω => ‖z t ω‖) μ)
    (hz_bound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂μ, ∀ t j : ℕ, (μ[fun η => ‖z (t + j) η‖ | ℱ t]) ω ≤ M)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n₁))
    (hx₀ : Measurable[ℱ 0] x₀) (hx₀_integrable : Integrable x₀ μ) :
    { predicates : SolutionPredicate Ω n₁ n₂ × SolutionPredicate Ω n₁ n₂ //
      (∀ (X : Process Ω n₁) (P : Process Ω n₂),
        predicates.1 X P ↔ solutionConditions Ω μ ℱ n₁ n₂ k A B z x₀ X P) ∧
      (∀ (X : Process Ω n₁) (P : Process Ω n₂),
        predicates.2 X P ↔ predicates.1 X P ∧
          ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ t : ℕ, (μ[fun η => ‖X t η‖ + ‖P t η‖ | ℱ 0]) ω ≤ C) }

end WantedExt.Economics.LinearRationalExpectationsSystemWanted
