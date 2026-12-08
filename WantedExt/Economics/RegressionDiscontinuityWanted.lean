/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace MathlibExt.Economics.RegressionDiscontinuityWanted

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The Taylor smoothness class `F_{T,p}(C; X)`: functions `g` that are `p - 1` times
differentiable at `0` from within `X` in the classical sense and whose order-`p - 1`
Taylor polynomial at `0` approximates `g` on `X` with remainder at most `C * |x| ^ p`.
Classical differentiability means each lower iterated derivative within `X` exists in a
relative neighbourhood of `0` in `X` (for `j < p - 2`, `∀ᶠ y in 𝓝[X] 0` the `j`-th
derivative is differentiable within `X` at `y`), and, when `2 ≤ p`, the `(p - 2)`-nd
iterated derivative is differentiable within `X` at `0`; there is no differentiability
condition when `p = 1`. The neighbourhood requirement rules out junk values of
`iteratedDerivWithin` (which is `0` where the derivative does not exist).
The source takes `g : X → ℝ`; here `g : ℝ → ℝ` with every condition relativized to `X`. -/
noncomputable def taylorSmoothnessClass (p : ℕ) (C : ℝ) (X : Set ℝ) : Set (ℝ → ℝ) :=
  {g : ℝ → ℝ |
    ((∀ j < p - 2, ∀ᶠ y in 𝓝[X] (0 : ℝ),
        DifferentiableWithinAt ℝ (iteratedDerivWithin j g X) X y) ∧
      (2 ≤ p → DifferentiableWithinAt ℝ (iteratedDerivWithin (p - 2) g X) X 0)) ∧
    ∀ x ∈ X,
      |g x - ∑ j ∈ Finset.range p,
        iteratedDerivWithin j g X 0 / (Nat.factorial j : ℝ) * x ^ j| ≤
        C * |x| ^ p}

/-- The regression-discontinuity jump `Lf = gPlus 0 - gMinus 0` of the one-sided
representatives `gPlus` (on `x ≥ 0`) and `gMinus` (on `x < 0`). -/
def regressionDiscontinuityJump (gPlus gMinus : ℝ → ℝ) : ℝ :=
  gPlus 0 - gMinus 0

/-- The regression-discontinuity jump as a function of `f` itself,
`Lf = f 0 - lim_{x ↑ 0} f x`, via the left-hand limit `limUnder (𝓝[<] 0) f`.
For `f` in the RD class this agrees with `gPlus 0 - gMinus 0` for any one-sided
representatives, hence does not depend on the choice of `gMinus`. -/
noncomputable def rdJump (f : ℝ → ℝ) : ℝ :=
  f 0 - limUnder (𝓝[<] (0 : ℝ)) f

/-- A linear estimator `L̂ = ∑ i, w (x i) * y i` for fixed design points `x`,
responses `y`, and weight function `w`. The source writes `w = wPlus - wMinus` with
`wPlus` vanishing on `(-∞, 0)` and `wMinus` on `[0, ∞)`. -/
def linearEstimator (n : ℕ) (x y : Fin n → ℝ) (w : ℝ → ℝ) : ℝ :=
  ∑ i, w (x i) * y i

/-- The bias `∑ i, w (x i) * f (x i) - Lf` of a linear estimator at `f`, with the
jump `Lf` as `rdJump f` on `f` itself. -/
noncomputable def estimatorBias (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  (∑ i, w (x i) * f (x i)) - rdJump f

/-- The worst-case bias `sup_{f ∈ G} bias_f(L̂)` over a class `G`, in the extended
reals so unbounded-above classes give `+∞` and the empty class gives `-∞`. -/
noncomputable def worstCaseBias (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (G : Set (ℝ → ℝ)) : EReal :=
  ⨆ f ∈ G, ((estimatorBias n x w f : ℝ) : EReal)

/-- The least bias `inf_{f ∈ G} bias_f(L̂)` over a class `G`, in the extended
reals so unbounded-below classes give `-∞` and the empty class gives `+∞`. -/
noncomputable def leastBias (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (G : Set (ℝ → ℝ)) : EReal :=
  ⨅ f ∈ G, ((estimatorBias n x w f : ℝ) : EReal)

/-- The variance `∑ i, w (x i) ^ 2 * σ2 (x i)` of a linear estimator for known
variance function `σ2`; `σ2` takes values in `NNReal`, encoding validity
(nonnegativity) of the known variances. The standard deviation `sd(L̂)` is its
square root. The expression involves no `f`, so the variance does not depend on `f`. -/
noncomputable def estimatorVariance (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ)
    (σ2 : ℝ → NNReal) : ℝ :=
  ∑ i, w (x i) ^ 2 * (σ2 (x i) : ℝ)

/-- **The regression-discontinuity Taylor class, jump, linear estimator and RD model.**
Fix an integer `p ≥ 1` (here `p : ℕ`) and a constant `C ≥ 0`. The class `F_{RDT,p}(C)`
consists of the functions `f : ℝ → ℝ` that agree on `x ≥ 0` with some `gPlus` in the
Taylor smoothness class `F_{T,p}(C; [0, ∞))` and on `x < 0` with some `gMinus` in
`F_{T,p}(C; (-∞, 0])` (`taylorSmoothnessClass` at `Set.Ici 0` and `Set.Iic 0`).
The jump is `rdJump f = f 0 - lim_{x ↑ 0} f x`, agreeing on the class with
`gPlus 0 - gMinus 0` (`regressionDiscontinuityJump`), hence independent of the choice
of representatives. Every weight function `w` has a decomposition
`w = wPlus - wMinus` with `wPlus` vanishing on `(-∞, 0)` and `wMinus` on `[0, ∞)`.
In the fixed-design RD model with `n` design points `x`, known valid variances
`σ2 : ℝ → NNReal`, responses `y i = f (x i) + u i` for `f` in the class and
independent centered Gaussian errors `u i ~ N(0, σ2 (x i))`, the linear estimator
`L̂ = ∑ i, w (x i) * y i` (`linearEstimator`) has expectation `∑ i, w (x i) * f (x i)`,
bias `estimatorBias` (`E L̂ - Lf`), worst-case and least bias `worstCaseBias` and
`leastBias` (extended-real sup/inf of the bias), and, as a sum of independent normals,
law `N(Lf + bias, ∑ i, w (x i)^2 * σ2 (x i))` (`gaussianReal`) with variance
`estimatorVariance`, independent of `f`.

Source: T. B. Armstrong and M. Kolesár, "Optimal inference in a class of regression
models", Econometrica 86(2):655–683, 2018, https://doi.org/10.3982/ECTA14434:
Section 2 (model (1), the classes `F_{T,p}(C; X)` and `F_{RDT,p}(C)`, linear
estimators (10)) and Section 3.2 (bias notation). -/
def_wanted regressionDiscontinuityModel (p : ℕ) (C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) :
    {F : Set (ℝ → ℝ) //
      (∀ f : ℝ → ℝ, f ∈ F ↔ ∃ gPlus gMinus : ℝ → ℝ,
        gPlus ∈ taylorSmoothnessClass p C (Set.Ici (0 : ℝ)) ∧
        gMinus ∈ taylorSmoothnessClass p C (Set.Iic (0 : ℝ)) ∧
        (∀ x : ℝ, 0 ≤ x → f x = gPlus x) ∧
        ∀ x : ℝ, x < 0 → f x = gMinus x) ∧
      (∀ f : ℝ → ℝ, rdJump f = f 0 - limUnder (𝓝[<] (0 : ℝ)) f) ∧
      (∀ f gPlus gMinus : ℝ → ℝ,
        gPlus ∈ taylorSmoothnessClass p C (Set.Ici (0 : ℝ)) →
        gMinus ∈ taylorSmoothnessClass p C (Set.Iic (0 : ℝ)) →
        (∀ x : ℝ, 0 ≤ x → f x = gPlus x) →
        (∀ x : ℝ, x < 0 → f x = gMinus x) →
        rdJump f = gPlus 0 - gMinus 0) ∧
      (∀ (n : ℕ) (x y : Fin n → ℝ) (w : ℝ → ℝ),
        linearEstimator n x y w = ∑ i, w (x i) * y i) ∧
      (∀ (w : ℝ → ℝ), ∃ wPlus wMinus : ℝ → ℝ,
        w = wPlus - wMinus ∧
        (∀ x : ℝ, x < 0 → wPlus x = 0) ∧
        ∀ x : ℝ, 0 ≤ x → wMinus x = 0) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ),
        estimatorBias n x w f = (∑ i, w (x i) * f (x i)) - rdJump f) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ) (G : Set (ℝ → ℝ)),
        worstCaseBias n x w G = ⨆ f ∈ G, ((estimatorBias n x w f : ℝ) : EReal)) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ) (G : Set (ℝ → ℝ)),
        leastBias n x w G = ⨅ f ∈ G, ((estimatorBias n x w f : ℝ) : EReal)) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ) (σ2 : ℝ → NNReal),
        estimatorVariance n x w σ2 = ∑ i, w (x i) ^ 2 * (σ2 (x i) : ℝ)) ∧
      ∀ (n : ℕ) (x : Fin n → ℝ) (w : ℝ → ℝ) (σ2 : ℝ → NNReal) (f : ℝ → ℝ),
        f ∈ F →
        ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (u : Fin n → Ω → ℝ),
          iIndepFun u P →
          (∀ i, HasLaw (u i) (gaussianReal 0 (σ2 (x i))) P) →
          let y : Fin n → Ω → ℝ := fun i ω => f (x i) + u i ω
          let Lhat : Ω → ℝ := fun ω => linearEstimator n x (fun i => y i ω) w
          (∫ ω, Lhat ω ∂P = ∑ i, w (x i) * f (x i)) ∧
          (∫ ω, Lhat ω ∂P - rdJump f = estimatorBias n x w f) ∧
          (∫ ω, Lhat ω ∂P = rdJump f + estimatorBias n x w f) ∧
          HasLaw Lhat
            (gaussianReal (rdJump f + estimatorBias n x w f)
              (∑ i, ⟨w (x i) ^ 2, sq_nonneg _⟩ * σ2 (x i))) P ∧
          (variance Lhat P = estimatorVariance n x w σ2) ∧
          (((∑ i, ⟨w (x i) ^ 2, sq_nonneg _⟩ * σ2 (x i) : NNReal) : ℝ) =
            estimatorVariance n x w σ2)}

end MathlibExt.Economics.RegressionDiscontinuityWanted
