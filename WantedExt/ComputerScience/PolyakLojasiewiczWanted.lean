/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open scoped BigOperators

namespace Cslib.MachineLearning.PolyakLojasiewicz

def SatisfiesPolyakLojasiewicz (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 < μ ∧ {x | IsMinOn f Set.univ x}.Nonempty ∧
    ∀ x, μ * (f x - ⨅ y, f y) ≤ 1 / 2 * ‖gradient f x‖ ^ 2

def SatisfiesPolyakLojasiewiczOn (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Differentiable ℝ f ∧ 0 < μ ∧ {x | IsMinOn f Set.univ x}.Nonempty ∧
    U.Nonempty ∧ sInf (f '' U) = ⨅ y, f y ∧
    ∀ x ∈ U, μ * (f x - ⨅ y, f y) ≤ 1 / 2 * ‖gradient f x‖ ^ 2

def HasQuadraticGrowth (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 < μ ∧ {x | IsMinOn f Set.univ x}.Nonempty ∧
    ∀ x, μ / 2 * (Metric.infDist x {z | IsMinOn f Set.univ z}) ^ 2 ≤
      f x - ⨅ y, f y

/-- **Polyak–Łojasiewicz and quadratic-growth conditions.** The missing data are
three predicates on functions `f : ℝ^d → ℝ`, with the defining conditions below.
Write `X* = {x | IsMinOn f Set.univ x}`, the set of `x` with `f x ≤ f y` for
every `y`, and `f* = ⨅ y, f y` for the global minimizer set and optimal value.

* **Global `μ`-PL condition:** `f` is differentiable, `μ > 0`, `X*` is
  nonempty, and `μ * (f x - f*) ≤ 1 / 2 * ‖gradient f x‖ ^ 2` for every `x`.
* **Local `μ`-PL condition on `U`:** `f` is differentiable, `μ > 0`, `X*` is
  nonempty, `U` is nonempty, `sInf (f '' U) = f*`, and
  `μ * (f x - f*) ≤ 1 / 2 * ‖gradient f x‖ ^ 2` for every `x ∈ U`.
* **`μ`-quadratic growth:** `f` is differentiable, `μ > 0`, `X*` is
  nonempty, and `μ / 2 * Metric.infDist x X* ^ 2 ≤ f x - f*` for every `x`,
  where `Metric.infDist x X*` is the infimum of `dist x x* = ‖x - x*‖`
  over `x* ∈ X*`.

The three equivalences identify these predicates with
`SatisfiesPolyakLojasiewicz`, `SatisfiesPolyakLojasiewiczOn`, and
`HasQuadraticGrowth`, respectively. No convexity is required. The local
condition requires `U.Nonempty` to exclude the empty set, whose real-valued
infimum in Mathlib is zero.

Polyak is cited for global PL, and Karimi, Nutini and Schmidt for global PL and
quadratic growth; the restriction to a nonempty set `U` with `inf_U f = f*` is an
adaptation here.

Sources: B. T. Polyak, *Gradient methods for the minimisation of functionals*,
USSR Computational Mathematics and Mathematical Physics 3(4) (1963), 864–878,
Section 2, https://doi.org/10.1016/0041-5553(63)90382-3; H. Karimi, J. Nutini,
and M. Schmidt, *Linear convergence of gradient and proximal-gradient methods
under the Polyak–Łojasiewicz condition*, ECML PKDD 2016, LNCS 9851, 795–811,
Section 2 and Appendix A, https://doi.org/10.1007/978-3-319-46128-1_50. -/
def_wanted polyakLojasiewiczConditions (d : ℕ) :
    { predicates :
        ((EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → Prop) ×
        ((EuclideanSpace ℝ (Fin d) → ℝ) → ℝ →
          Set (EuclideanSpace ℝ (Fin d)) → Prop) ×
        ((EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → Prop) //
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
        (U : Set (EuclideanSpace ℝ (Fin d))),
        (predicates.1 f μ ↔ SatisfiesPolyakLojasiewicz d f μ) ∧
        (predicates.2.1 f μ U ↔ SatisfiesPolyakLojasiewiczOn d f μ U) ∧
        (predicates.2.2 f μ ↔ HasQuadraticGrowth d f μ) }

end Cslib.MachineLearning.PolyakLojasiewicz
