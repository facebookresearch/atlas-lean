/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Randomly switched Lotka–Volterra systems with a common equilibrium never converge

For `i ∈ E = {0, 1}` let `Fⁱ(x, y) = (x (aᵢ - bᵢ y), y (-cᵢ + dᵢ x))` with
`aᵢ, bᵢ, cᵢ, dᵢ > 0` be Lotka–Volterra predator-prey vector fields (prey `x`,
predator `y`), with positive equilibria `(cᵢ / dᵢ, aᵢ / bᵢ)`. Let `(Iₜ)` be a
continuous-time Markov chain on `E` with jump rates `k₀, k₁ > 0`, and let
`Xₜ = (xₜ, yₜ)` solve `Ẋₜ = F^(Iₜ)(Xₜ)` from `X₀` in the open positive quadrant;
`(X, I)` is a piecewise deterministic Markov process. The two systems share a
common equilibrium `(p, q) = (c₀ / d₀, a₀ / b₀) = (c₁ / d₁, a₁ / b₁)`, and
`F⁰, F¹` are not collinear.

**Theorem.** There exist `ε > 0`, `η > 1`, `θ > 0` and `C > 0` such that for all
`x` in the open positive quadrant minus `(p, q)` and all `i ∈ E`,
`E_{x,i}[η ^ τ^ε] ≤ C (1 + d(x, (p, q)) ^ (-θ))` where
`τ^ε = inf {t ≥ 0 : d(Xₜ, (p, q)) ≥ ε}` (with `η ^ ∞ = ∞`) and `d` is the
Euclidean distance on the plane.

Consequently, from every initial condition `(x₀, y₀) ≠ (p, q)`, almost surely
`limsup xₜ = limsup yₜ = +∞` and `liminf xₜ = liminf yₜ = 0`.

Each deterministic system has only neutrally stable closed orbits around `(p, q)`;
an earlier dichotomy showed the switched process either converges to `(p, q)`
almost surely or oscillates as above, and this theorem shows convergence never
happens.

Sources: A. Hening and E. Strickler, "On a Predator-Prey System with Random
Switching that Never Converges to its Equilibrium", SIAM J. Math. Anal. 51
(2019), 3625–3640, doi:10.1137/18m1196042; arXiv:1710.01220,
doi:10.48550/arXiv.1710.01220, Sections 1–3.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.SwitchingLotkaVolterraWanted

open MeasureTheory Filter
open scoped BigOperators

/-- **Switched Lotka–Volterra parameters.** For each `i ∈ E = {0, 1}` (as `Fin 2`),
`aᵢ, bᵢ, cᵢ, dᵢ > 0` are the Lotka–Volterra coefficients and `kᵢ > 0` is the jump
rate out of state `i` of the switching chain. The two systems share the common
equilibrium `(c₀ / d₀, a₀ / b₀) = (c₁ / d₁, a₁ / b₁)`. -/
structure Params where
  /-- Prey growth rates. -/
  a : Fin 2 → ℝ
  /-- Predation rates. -/
  b : Fin 2 → ℝ
  /-- Predator death rates. -/
  c : Fin 2 → ℝ
  /-- Predator conversion rates. -/
  d : Fin 2 → ℝ
  /-- Jump rates of the switching chain. -/
  k : Fin 2 → ℝ
  /-- Prey growth rates are positive. -/
  a_pos : ∀ i, 0 < a i
  /-- Predation rates are positive. -/
  b_pos : ∀ i, 0 < b i
  /-- Predator death rates are positive. -/
  c_pos : ∀ i, 0 < c i
  /-- Predator conversion rates are positive. -/
  d_pos : ∀ i, 0 < d i
  /-- Jump rates are positive. -/
  k_pos : ∀ i, 0 < k i
  /-- The two systems share a common equilibrium. -/
  common : c 0 / d 0 = c 1 / d 1 ∧ a 0 / b 0 = a 1 / b 1

namespace Params

/-- **Lotka–Volterra vector field.**
`Fⁱ(x, y) = (x (aᵢ - bᵢ y), y (-cᵢ + dᵢ x))`. -/
def field (p : Params) (i : Fin 2) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (p.a i - p.b i * z.2), z.2 * (-p.c i + p.d i * z.1))

/-- **Common equilibrium.** `(p, q) = (c₀ / d₀, a₀ / b₀)`, which equals
`(c₁ / d₁, a₁ / b₁)` by `common`. -/
noncomputable def equilibrium (p : Params) : ℝ × ℝ :=
  (p.c 0 / p.d 0, p.a 0 / p.b 0)

/-- **Stationary distribution of the switching chain.**
`π₀ = k₁ / (k₀ + k₁)` and `π₁ = k₀ / (k₀ + k₁)`. -/
noncomputable def statDist (p : Params) (j : Fin 2) : ℝ :=
  if j = 0 then p.k 1 / (p.k 0 + p.k 1) else p.k 0 / (p.k 0 + p.k 1)

/-- **Transition probabilities of the switching chain.** For the two-state chain
jumping `0 → 1` at rate `k₀` and `1 → 0` at rate `k₁`, with `s = k₀ + k₁`,
`Pᵢⱼ(t) = πⱼ + (δᵢⱼ - πⱼ) e ^ (-s t)`. -/
noncomputable def transProb (p : Params) (i j : Fin 2) (t : ℝ) : ℝ :=
  p.statDist j + ((if i = j then (1 : ℝ) else 0) - p.statDist j) *
    Real.exp (-(p.k 0 + p.k 1) * t)

/-- **Euclidean distance on the plane.** The norm on `ℝ × ℝ` is the maximum of
the coordinate norms, not the Euclidean norm used by the source, so the
Euclidean distance `d(z, w) = √((z₁ - w₁)² + (z₂ - w₂)²)` is defined explicitly
and used in both `exitTime` and the expectation bound. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- **Exit time from the `ε`-ball.** `τ^ε = inf {t ≥ 0 : d(Xₜ, (p, q)) ≥ ε}`
with `d` the Euclidean distance, as an extended nonnegative real (`∞` if the
path never exits). -/
noncomputable def exitTime {Ω : Type} (p : Params) (X : Ω → ℝ → ℝ × ℝ)
    (ε : ℝ) (ω : Ω) : ENNReal :=
  sInf {r : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ (t.toNNReal : ENNReal) = r ∧
    ε ≤ euclidDist (X ω t) p.equilibrium}

end Params

/-- **Random switching prevents convergence to the common equilibrium.** Let the
Lotka–Volterra coefficients and jump rates be positive (`Params`), let the two
systems share the common equilibrium `(p, q) = (c₀ / d₀, a₀ / b₀)` (`common`),
and suppose `F⁰, F¹` are not collinear (`hnoncoll`). Let `(X, I)` be the piecewise
deterministic Markov process with laws `law x i` indexed by the initial
condition: each law is a probability measure (`hprob`), the processes are jointly
measurable (`hXmeas`, `hImeas`), start from `(x, i)` (`hinit`), stay in the open
positive quadrant (`hpos`), have continuous population paths (`hcont`), finitely
many switches on each compact time interval (`hjumps`), solve `Ẋ = Fᴵ(X)` wherever
the discrete component does not jump (`hode`), and switch as the two-state
continuous-time Markov chain with jump rates `k₀, k₁` (`hswitch`, via its
finite-dimensional distributions). Then there exist `ε > 0`, `η > 1`, `θ > 0`
and `C > 0` such that for every `x` in the open positive quadrant minus `(p, q)`
and every `i`, `E_{x,i}[η ^ τ^ε] ≤ C (1 + d(x, (p, q)) ^ (-θ))` with `d` the
Euclidean distance, and from every such initial condition, almost surely
`limsup xₜ = limsup yₜ = +∞` and `liminf xₜ = liminf yₜ = 0`.

The non-collinearity hypothesis is read existentially (the fields are independent
at some point of the open positive quadrant), since both fields vanish at the
common equilibrium. Joint measurability is the standard regularity condition
making the exit time and the expectations well defined.

Sources: A. Hening and E. Strickler, "On a Predator-Prey System with Random
Switching that Never Converges to its Equilibrium", SIAM J. Math. Anal. 51
(2019), 3625–3640, doi:10.1137/18m1196042, Section 1 (model, dichotomy, main
theorem); arXiv:1710.01220, doi:10.48550/arXiv.1710.01220, Sections 1–3. -/
public theorem_wanted switching_prevents_convergence (p : Params)
    (hnoncoll : ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
      (p.field 0 z).1 * (p.field 1 z).2 - (p.field 0 z).2 * (p.field 1 z).1 ≠ 0)
    {Ω : Type} [MeasurableSpace Ω]
    (X : Ω → ℝ → ℝ × ℝ) (I : Ω → ℝ → Fin 2)
    (law : (ℝ × ℝ) → Fin 2 → Measure Ω)
    (hprob : ∀ x i, IsProbabilityMeasure (law x i))
    (hXmeas : Measurable (Function.uncurry X))
    (hImeas : Measurable (Function.uncurry I))
    (hinit : ∀ x i, ∀ᵐ ω ∂(law x i), X ω 0 = x ∧ I ω 0 = i)
    (hpos : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → 0 < (X ω t).1 ∧ 0 < (X ω t).2)
    (hcont : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ContinuousOn (X ω) (Set.Ici 0))
    (hjumps : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ T : ℝ, 0 ≤ T →
        ∃ J : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ J → ContinuousAt (I ω) t)
    (hode : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ᵐ ω ∂(law x i), ∀ t, 0 ≤ t → ContinuousAt (I ω) t →
        HasDerivAt (X ω) (p.field (I ω t) (X ω t)) t)
    (hswitch : ∀ x i, 0 < x.1 → 0 < x.2 →
      ∀ (t : ℕ → ℝ), StrictMono t → 0 ≤ t 0 →
      ∀ (s : ℕ → Fin 2), ∀ n : ℕ,
        (law x i).real {ω | ∀ j ≤ n, I ω (t j) = s j} =
          p.transProb i (s 0) (t 0) *
            ∏ j ∈ Finset.range n, p.transProb (s j) (s (j + 1)) (t (j + 1) - t j)) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 1 < η ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → x ≠ p.equilibrium → ∀ i : Fin 2,
        ∫⁻ ω, (if p.exitTime X ε ω = ⊤ then ⊤
            else ENNReal.ofReal (Real.rpow η (p.exitTime X ε ω).toReal)) ∂(law x i) ≤
          ENNReal.ofReal (C * (1 + Real.rpow (Params.euclidDist x p.equilibrium) (-θ)))) ∧
    ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → x₀ ≠ p.equilibrium → ∀ i : Fin 2,
      ∀ᵐ ω ∂(law x₀ i),
        Filter.limsup (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = ⊤ ∧
        Filter.limsup (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = ⊤ ∧
        Filter.liminf (fun t : ℝ => ((X ω t).1 : EReal)) Filter.atTop = 0 ∧
        Filter.liminf (fun t : ℝ => ((X ω t).2 : EReal)) Filter.atTop = 0

end WantedExt.Biology.SwitchingLotkaVolterraWanted
