/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Endemic equilibrium of an age-structured dengue model

In the age-structured SIS host model of dengue transmission of Ganegoda, Götz and Wijaya, with
the vector compartment replaced by its quasi-equilibrium, the equilibrium infected fraction
`w(x)` at age `x ∈ [0, A]` solves `w' = -γ w + θ(x) (1 - w) Q(w)`, `w(0) = 0`, where
`Q(w) = (1/N) ∫₀ᴬ p w` is the overall infected fraction. This file states the reduction of that
problem to a scalar fixed-point equation for `Q`, the threshold behaviour of its solutions in the
basic reproductive number, and the local convergence of the associated fixed-point iteration.

Source: N. C. Ganegoda, T. Götz and K. P. Wijaya, "An Age-Dependent Model for Dengue
Transmission: Analysis and Comparison to Field Data from Semarang, Indonesia",
arXiv:1908.09256 (2019), Sections 2 and 3, https://doi.org/10.48550/arXiv.1908.09256.
-/

@[expose] public section

namespace WantedExt.Biology.AgeStructuredDengueWanted

open MeasureTheory Set Filter Topology

/-- The cumulative transmission rate Λ(x, s) = ∫ over t from s to x of θ(t). -/
noncomputable def cumulativeRate (θ : ℝ → ℝ) (x s : ℝ) : ℝ :=
  ∫ t in s..x, θ t

/-- The kernel k(x, s) = (p(x) / N) θ(s) exp(−γ (x − s)). -/
noncomputable def kernel (N γ : ℝ) (p θ : ℝ → ℝ) (x s : ℝ) : ℝ :=
  p x / N * θ s * Real.exp (-(γ * (x - s)))

/-- The triangle Ω = {(x, s) : 0 ≤ s ≤ x ≤ A} of pairs (age, earlier age). -/
def triangle (A : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ A}

/-- The basic reproductive number R₀ = ∬ over (x, s) ∈ Ω of k(x, s), the integral with respect
to Lebesgue measure on the plane, with k = `kernel N γ p θ` and Ω = `triangle A`. -/
noncomputable def reproductionNumber (A N γ : ℝ) (p θ : ℝ → ℝ) : ℝ :=
  ∫ q in triangle A, kernel N γ p θ q.1 q.2

/-- The iteration map T(Q) = Q ∬ over (x, s) ∈ Ω of k(x, s) exp(−Q Λ(x, s)), the integral with
respect to Lebesgue measure on the plane, with k = `kernel N γ p θ`, Λ = `cumulativeRate θ` and
Ω = `triangle A`. Its fixed points are the solutions of the scalar equilibrium equation. -/
noncomputable def iterationMap (A N γ : ℝ) (p θ : ℝ → ℝ) (Q : ℝ) : ℝ :=
  Q * ∫ q in triangle A,
    kernel N γ p θ q.1 q.2 * Real.exp (-(Q * cumulativeRate θ q.1 q.2))

/-- The infection profile w(x; Q) = Q exp(−γ x) ∫ over s from 0 to x of
exp(γ s) θ(s) exp(−Q Λ(x, s)), with Λ = `cumulativeRate θ`, for a given overall infected
fraction Q. -/
noncomputable def profile (γ : ℝ) (θ : ℝ → ℝ) (Q x : ℝ) : ℝ :=
  Q * Real.exp (-(γ * x)) *
    ∫ s in 0..x, Real.exp (γ * s) * θ s * Real.exp (-(Q * cumulativeRate θ x s))

/-- The overall infected fraction Q(w) = (1/N) ∫ over y from 0 to A of p(y) w(y) of an age
profile w. -/
noncomputable def infectedFraction (A N : ℝ) (p w : ℝ → ℝ) : ℝ :=
  (∫ y in 0..A, p y * w y) / N

/-- `w` solves the profile equation with a given overall infected fraction `Q` on `[0, A]`:
w(0) = 0 and, at every age x ∈ [0, A], w has derivative −γ w(x) + θ(x) (1 − w(x)) Q within
`[0, A]`. -/
def SolvesProfileODE (A γ : ℝ) (θ : ℝ → ℝ) (Q : ℝ) (w : ℝ → ℝ) : Prop :=
  w 0 = 0 ∧ ∀ x ∈ Icc 0 A,
    HasDerivWithinAt w (-(γ * w x) + θ x * (1 - w x) * Q) (Icc 0 A) x

/-- `w` is an equilibrium age profile of infection: it solves the profile equation on `[0, A]`
with the overall infected fraction Q = `infectedFraction A N p w` that it generates itself, that
is, w′ = −γ w + θ(x) (1 − w) Q(w) and w(0) = 0. -/
def IsEquilibrium (A N γ : ℝ) (p θ w : ℝ → ℝ) : Prop :=
  SolvesProfileODE A γ θ (infectedFraction A N p w) w

/-- **Endemic equilibrium of the age-structured dengue model as a scalar fixed point.**
Let `γ > 0` and `A > 0`, let `p` and `θ` be continuous and positive on `[0, A]`, and let
`(1/N) ∫₀ᴬ p = 1`. Write R₀ = `reproductionNumber A N γ p θ`, T = `iterationMap A N γ p θ`,
w(·; Q) = `profile γ θ Q` and θ_max = `sSup (θ '' Icc 0 A)`, the maximum of `θ` on `[0, A]`.

*Reduction.* For every real `Q`, `w(·; Q)` is, on `[0, A]`, the unique solution of
`w' = -γ w + θ(x) (1 - w) Q`, `w(0) = 0`, and `Q(w(·; Q)) = T(Q)`. Hence equilibrium profiles
`w` correspond exactly to fixed points `Q = T(Q)`: each equilibrium agrees on `[0, A]` with
`w(·; Q(w))` and `Q(w)` is a fixed point; each fixed point `Q` gives the equilibrium `w(·; Q)`
with `Q(w(·; Q)) = Q`.

*(1)* For `Q > 0`, `w(0; Q) = 0` and `0 < w(x; Q) < 1` for `0 < x ≤ A`; every fixed point
`Q > 0` satisfies `Q < 1`.

*(2)* R₀ > 0 and `T(0) = 0`. If R₀ ≤ 1, `Q = 0` is the only nonnegative fixed point. If R₀ > 1,
there is a fixed point `Q* ∈ (0, 1)`, the only positive one, and
`Q* < (R₀ - 1) / (γ / (γ + θ_max) + R₀ - 1)`; this bound, as a function of R₀, tends to `0` as
R₀ → 1⁺.

*(3)* `T` has derivative R₀ at `0`. If R₀ < 1, the iteration `Q ↦ T(Q)` converges to `0` from
every starting value in some neighbourhood of `0`. If 1 < R₀ < 2e, `T` has a derivative of
absolute value less than `1` at `Q*`, the iteration converges to `Q*` from every starting value
in some neighbourhood of `Q*`, and `0` is repelling: on some punctured neighbourhood of `0`,
`|T(Q)| > |Q|`.

The integrals over Ω are with respect to Lebesgue measure on the plane. Uniqueness in (2)
concerns nonnegative solutions, the only ones the source considers. The derivation of the
equilibrium problem from the host–vector model and the fit of `θ` to hospitalization data are
not part of this statement.

Source: N. C. Ganegoda, T. Götz and K. P. Wijaya, "An Age-Dependent Model for Dengue
Transmission: Analysis and Comparison to Field Data from Semarang, Indonesia",
arXiv:1908.09256 (2019), Section 2 (model reduction) and Section 3 (Lemmas 1–5, Theorem 6,
Theorem 7, Lemmas 8–9, Theorem 10), https://doi.org/10.48550/arXiv.1908.09256. -/
theorem_wanted endemic_equilibrium_as_scalar_fixed_point
    (A N γ : ℝ) (p θ : ℝ → ℝ)
    (hγ : 0 < γ) (hA : 0 < A)
    (hp : ContinuousOn p (Icc 0 A)) (hp_pos : ∀ x ∈ Icc 0 A, 0 < p x)
    (hθ : ContinuousOn θ (Icc 0 A)) (hθ_pos : ∀ x ∈ Icc 0 A, 0 < θ x)
    (hN : (∫ x in 0..A, p x) / N = 1) :
    -- Reduction: the profile equation for a given `Q`, and the scalar equation.
    (∀ (Q : ℝ) (w : ℝ → ℝ),
      SolvesProfileODE A γ θ Q w ↔ EqOn w (profile γ θ Q) (Icc 0 A)) ∧
    (∀ Q : ℝ, infectedFraction A N p (profile γ θ Q) = iterationMap A N γ p θ Q) ∧
    (∀ w : ℝ → ℝ, IsEquilibrium A N γ p θ w →
      iterationMap A N γ p θ (infectedFraction A N p w) = infectedFraction A N p w ∧
      EqOn w (profile γ θ (infectedFraction A N p w)) (Icc 0 A)) ∧
    (∀ Q : ℝ, iterationMap A N γ p θ Q = Q →
      IsEquilibrium A N γ p θ (profile γ θ Q) ∧
      infectedFraction A N p (profile γ θ Q) = Q) ∧
    -- (1) Bounds on the profile and on positive fixed points.
    (∀ Q : ℝ, 0 < Q → profile γ θ Q 0 = 0 ∧
      ∀ x ∈ Ioc 0 A, 0 < profile γ θ Q x ∧ profile γ θ Q x < 1) ∧
    (∀ Q : ℝ, 0 < Q → iterationMap A N γ p θ Q = Q → Q < 1) ∧
    -- (2) Existence and uniqueness of equilibria.
    0 < reproductionNumber A N γ p θ ∧
    iterationMap A N γ p θ 0 = 0 ∧
    (reproductionNumber A N γ p θ ≤ 1 →
      ∀ Q : ℝ, 0 ≤ Q → iterationMap A N γ p θ Q = Q → Q = 0) ∧
    Tendsto (fun R : ℝ => (R - 1) / (γ / (γ + sSup (θ '' Icc 0 A)) + R - 1))
      (𝓝[>] 1) (𝓝 0) ∧
    -- (3) The fixed-point iteration.
    HasDerivAt (iterationMap A N γ p θ) (reproductionNumber A N γ p θ) 0 ∧
    (reproductionNumber A N γ p θ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ Q₀ : ℝ, |Q₀| < δ →
        Tendsto (fun j : ℕ => (iterationMap A N γ p θ)^[j] Q₀) atTop (𝓝 0)) ∧
    (1 < reproductionNumber A N γ p θ →
      ∃ Qs : ℝ, 0 < Qs ∧ Qs < 1 ∧ iterationMap A N γ p θ Qs = Qs ∧
        (∀ Q : ℝ, 0 < Q → iterationMap A N γ p θ Q = Q → Q = Qs) ∧
        Qs < (reproductionNumber A N γ p θ - 1) /
          (γ / (γ + sSup (θ '' Icc 0 A)) + reproductionNumber A N γ p θ - 1) ∧
        (reproductionNumber A N γ p θ < 2 * Real.exp 1 →
          (∃ d : ℝ, HasDerivAt (iterationMap A N γ p θ) d Qs ∧ |d| < 1) ∧
          (∃ δ : ℝ, 0 < δ ∧ ∀ Q₀ : ℝ, |Q₀ - Qs| < δ →
            Tendsto (fun j : ℕ => (iterationMap A N γ p θ)^[j] Q₀) atTop (𝓝 Qs)) ∧
          (∃ δ : ℝ, 0 < δ ∧ ∀ Q : ℝ, Q ≠ 0 → |Q| < δ →
            |Q| < |iterationMap A N γ p θ Q|)))

end WantedExt.Biology.AgeStructuredDengueWanted
