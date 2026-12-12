/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Monotone.Basic

/-!
# Separatrix criterion for large-amplitude oscillations near a singular Hopf bifurcation

Sadhu studies one prey and two competing predators on two time scales. Near a folded
saddle-node of type II the system is locally equivalent to the three-dimensional normal form

`u' = v + u²/2 + δ(αu + F₁₃uw + F₁₁₁u³/6)`, `v' = -u`, `w' = δ(H₃w + H₁₁u²/2)`,

in which `α` unfolds the singular Hopf bifurcation and `F₁₃, F₁₁₁, H₃, H₁₁` are explicit in the
ecological parameters; `normalField` is that field, the source's normal form without its
`O(δ²)` remainder. Freezing `w = λ` gives the planar fast system `u' = v + f_{λ,δ}(u)`,
`v' = -u` of `planarF`, whose linearisation at the origin has trace `δ(α + F₁₃λ)`, so that the
frozen Hopf value is exactly `lamH = -α/F₁₃` (the source's `λ_H(α) = -α/F₁₃ + O(δ)`, whose
remainder comes from the terms dropped here).

A planar orbit from `(0, v_λ)` with `v_λ > 0` is a graph `v = q(u)` until `u'` first vanishes:
`IsFirstArc` says that `q` solves the orbital equation `q' = -u/(q + f_{λ,δ})` on such an arc
`[0, U]`. The arc is `IsTypeIArc` (small amplitude) when `q'` is monotone on it and
`IsTypeIIArc` (large amplitude) when `q'` has two local extrema there, and `vStar` is the
critical threshold `v*_α(λ) = sup {v_λ > 0 : q'' < 0 on the first arc}`, whose orbit is the
separatrix between the two. In three dimensions, `IsTypeIIOscillation` says that the
trajectory leaves the region `Omega` and crosses the inflection surface `inflectionSurface`
outwards, the outward direction being that of increasing `v - v_-^w(u)`, whose gradient is the
surface's normal.

## Main statements

* `separatrix_tangent_inflection`: the page's lemma (i), the separatrix is tangent to the
  inflection curve at `u = -1/(δF₁₁₁)`.
* `vStar_strictAntiOn`: the page's lemma (ii), the threshold decreases in `λ` and in `α`.
* `isTypeIIOscillation_iff`: the page's theorem, the early-warning criterion: a trajectory
  makes a large-amplitude oscillation exactly when it crosses the half-plane `u = 0` above the
  threshold of its current slow level, that level being above `λ_c(α)`.

The thresholds `α_c`, `α_s` and `λ_c` of the theorem are the ones the page describes rather
than computes — the largest unfolding value whose planar orbits miss the singular canard, the
bound below which the Hopf cycle stays the unique attractor, and the level at which the
separatrix closes into a periodic orbit — so the statement asserts their existence instead of
naming them, as the source's own formulation does.

Source: Susmita Sadhu, "Analysis of long-term transients and detection of early warning signs
of major population changes in a two-timescale ecosystem", Journal of Mathematical Biology 85
(2022), https://doi.org/10.1007/s00285-022-01805-4; preprint arXiv:2105.09411 (2021),
https://doi.org/10.48550/arXiv.2105.09411, Section 2, Theorem 3.1, Section 3.3, Lemmas 3.1 and
3.2 and Theorem 3.3, whose numbering these statements follow.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationDynamics.SingularHopfSeparatrixWanted

open Set

/-- The nonlinearity `f_{λ,δ}(u) = (δ(α + F₁₃λ) + u/2 + δF₁₁₁u²/6) u` of the frozen planar fast
system `u' = v + f_{λ,δ}(u)`, `v' = -u`. -/
noncomputable def planarF (α F13 F111 δ lam u : ℝ) : ℝ :=
  (δ * (α + F13 * lam) + u / 2 + δ / 6 * F111 * u ^ 2) * u

/-- The derivative `f'_{λ,δ}(u) = δ(α + F₁₃λ) + u + δF₁₁₁u²/2` of `planarF` in `u`. -/
noncomputable def planarFDeriv (α F13 F111 δ lam u : ℝ) : ℝ :=
  δ * (α + F13 * lam) + u + δ / 2 * F111 * u ^ 2

/-- The Hopf value `λ_H = -α/F₁₃` of the frozen planar system: the trace of its linearisation
at the origin is `δ(α + F₁₃λ)`, which vanishes there. -/
noncomputable def lamH (α F13 : ℝ) : ℝ := -α / F13

/-- The branch `v_-^λ(u) = (-2f + uf' - √(u²(f'² - 4)))/2` of the inflection curve of the
frozen planar system, with `f = f_{λ,δ}` and `f' = f'_{λ,δ}` at `u`. -/
noncomputable def vMinus (α F13 F111 δ lam u : ℝ) : ℝ :=
  (-2 * planarF α F13 F111 δ lam u + u * planarFDeriv α F13 F111 δ lam u -
      √(u ^ 2 * (planarFDeriv α F13 F111 δ lam u ^ 2 - 4))) / 2

/-- The frozen planar fast system at level `λ`: `u' = v + f_{λ,δ}(u)`, `v' = -u`. -/
noncomputable def planarField (α F13 F111 δ lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + planarF α F13 F111 δ lam p.1, -p.1)

/-- `v > 0` is a crossing of the positive `v`-axis by a periodic orbit of the frozen planar
system at level `λ`: the orbit through `(0, v)` returns to that point after a positive time. -/
def IsFrozenCycleCrossing (α F13 F111 δ lam v : ℝ) : Prop :=
  0 < v ∧ ∃ (T : ℝ) (z : ℝ → ℝ × ℝ), 0 < T ∧ z 0 = (0, v) ∧ z T = (0, v) ∧
    IsIntegralCurveOn z (fun _ => planarField α F13 F111 δ lam) (Icc 0 T)

/-- The vector field of the three-dimensional normal form at `(u, v, w)`:
`(v + u²/2 + δ(αu + F₁₃uw + F₁₁₁u³/6), -u, δ(H₃w + H₁₁u²/2))`. -/
noncomputable def normalField (α F13 F111 H3 H11 δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1 + p.1 ^ 2 / 2 + δ * (α * p.1 + F13 * p.1 * p.2.2 + F111 * p.1 ^ 3 / 6),
    -p.1,
    δ * (H3 * p.2.2 + H11 * p.1 ^ 2 / 2))

/-- The first arc of the planar orbit from `(0, vlam)`: `q` runs from `q 0 = vlam` to the
first `u = U > 0` at which `u' = q + f_{λ,δ}` vanishes, solving the orbital equation
`q' = -u/(q + f_{λ,δ})` in between. The continuity on `[0, U]` is what ties `q` to the orbit
through `(0, vlam)`: the orbital equation alone, on the open interval, is met by every orbit
segment over it. -/
def IsFirstArc (α F13 F111 δ lam vlam U : ℝ) (q : ℝ → ℝ) : Prop :=
  0 < vlam ∧ 0 < U ∧ q 0 = vlam ∧ ContinuousOn q (Icc 0 U) ∧
    (∀ u ∈ Ico 0 U, 0 < q u + planarF α F13 F111 δ lam u) ∧
    q U + planarF α F13 F111 δ lam U = 0 ∧
    ∀ u ∈ Ioo 0 U, HasDerivAt q (-u / (q u + planarF α F13 F111 δ lam u)) u

/-- A first arc is of Type I, the small-amplitude case, when `q'` decreases on it. The source
says "`q'(u)` is monotonically decreasing"; the page says only "monotone", which would also
admit an increasing `q'`. -/
def IsTypeIArc (U : ℝ) (q : ℝ → ℝ) : Prop :=
  AntitoneOn (deriv q) (Ioo 0 U)

/-- A first arc is of Type II, the large-amplitude case, when `q'` has two local extrema on
it. -/
def IsTypeIIArc (U : ℝ) (q : ℝ → ℝ) : Prop :=
  ∃ u₁ ∈ Ioo 0 U, ∃ u₂ ∈ Ioo 0 U, u₁ < u₂ ∧ IsLocalExtr (deriv q) u₁ ∧ IsLocalExtr (deriv q) u₂

/-- The critical threshold `v*_α(λ) = sup {v_λ > 0 : q'' < 0 on the first arc}`, whose orbit is
the separatrix between the two types of planar orbit. -/
noncomputable def vStar (α F13 F111 δ lam : ℝ) : ℝ :=
  sSup {vlam : ℝ | 0 < vlam ∧ ∀ (U : ℝ) (q : ℝ → ℝ), IsFirstArc α F13 F111 δ lam vlam U q →
    ∀ u ∈ Ioo 0 U, deriv (deriv q) u < 0}

/-- The singular canard `Γ⁰`: the level `k = 0` of the first integral
`(u² + 2v - 2)e^v = -k` of the layer problem, that is the parabola `v = 1 - u²/2`. -/
def SingularCanard : Set (ℝ × ℝ) := {p | p.2 = 1 - p.1 ^ 2 / 2}

/-- The unfolding values at most `αs` whose frozen planar solutions from small initial data
never meet the singular canard, at every slow level of `(λ_H(α), 0]`. The source's `α_c` is the
supremum of this set. -/
def CanardFree (F13 F111 δ αs : ℝ) : Set ℝ :=
  {α | 0 < α ∧ α ≤ αs ∧ ∀ lam ∈ Ioc (lamH α F13) 0, ∃ ρ > 0, ∀ z : ℝ → ℝ × ℝ,
    IsIntegralCurveOn z (fun _ => planarField α F13 F111 δ lam) (Ici 0) →
    (z 0).1 ≠ 0 → |(z 0).1| < ρ → (z 0).2 ≠ 0 → |(z 0).2| < ρ →
    ∀ τ > 0, z τ ∉ SingularCanard}

/-- The region `Ω(α) = {(a, b, c) : b ≤ 1 - a²/2, c ∈ [λ_H, 0]}` that a large-amplitude
oscillation leaves. -/
def Omega (α F13 : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ≤ 1 - p.1 ^ 2 / 2 ∧ p.2.2 ∈ Icc (lamH α F13) 0}

/-- The surface `𝒢 = {(u, v_-^λ(u), λ) : u^λ₁ ≤ u ≤ u^λ₂, λ_H ≤ λ < 0}` of the inflection
curves, the two bounds being the roots of `f'_{λ,δ}(u) = 2`, between which `f'_{λ,δ} ≥ 2`. -/
def inflectionSurface (α F13 F111 δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | lamH α F13 ≤ p.2.2 ∧ p.2.2 < 0 ∧ 2 ≤ planarFDeriv α F13 F111 δ p.2.2 p.1 ∧
    p.2.1 = vMinus α F13 F111 δ p.2.2 p.1}

/-- A trajectory makes a Type II (large-amplitude) oscillation when it leaves `Ω(α)` and
crosses the inflection surface outwards: at the crossing time the signed distance
`v - v_-^w(u)` to the surface, whose gradient is the surface's normal, increases. -/
def IsTypeIIOscillation (α F13 F111 δ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  (∃ t > 0, γ t ∉ Omega α F13) ∧
    ∃ t > 0, γ t ∈ inflectionSurface α F13 F111 δ ∧
      0 < deriv (fun r => (γ r).2.1 - vMinus α F13 F111 δ (γ r).2.2 (γ r).1) t

/-- **The separatrix is tangent to the inflection curve** (Sadhu, Lemma 3.1). For `F₁₃ > 0`,
`F₁₁₁ < 0`, `α > 0`, a frozen level `λ ∈ (λ_H, 0]` and every `δ > 0` small enough for that
level, the point `u* = -1/(δF₁₁₁)` lies on the first arc of the separatrix, the orbit from the
critical threshold `v*_α(λ)`, and there the arc meets the branch `v_-^λ` of the inflection
curve with the same value and the same slope.

Source: Sadhu (2021), Lemma 3.1. -/
theorem_wanted separatrix_tangent_inflection (α F13 F111 : ℝ) (hF13 : 0 < F13)
    (hF111 : F111 < 0) (hα : 0 < α) :
    ∀ lam ∈ Ioc (lamH α F13) 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (U : ℝ) (q : ℝ → ℝ),
      IsFirstArc α F13 F111 δ lam (vStar α F13 F111 δ lam) U q →
      -1 / (δ * F111) ∈ Ioo 0 U ∧
        q (-1 / (δ * F111)) = vMinus α F13 F111 δ lam (-1 / (δ * F111)) ∧
        deriv q (-1 / (δ * F111)) = deriv (vMinus α F13 F111 δ lam) (-1 / (δ * F111))

/-- **The threshold falls as the slow level and the unfolding rise** (Sadhu, Lemma 3.2). For
`F₁₃ > 0` and `F₁₁₁ < 0`, the critical threshold `v*_α(λ)` is strictly decreasing in `λ` on
`(λ_H(α), 0]` for each `α > 0` and every `δ > 0` small enough for that `α`, and strictly
decreasing in `α` on the unfolding values at most `α_max` whose interval contains `λ`, for
every `δ > 0` small enough for that `λ` and that bound. The `α` direction is the source's
Remark 3.1, which keeps Section 3.3's standing bound `α ≤ α_s`; without a bound on `α` the
perturbative picture is lost, and the threshold is no longer decreasing.

Source: Sadhu (2021), Lemma 3.2. -/
theorem_wanted vStar_strictAntiOn (F13 F111 : ℝ) (hF13 : 0 < F13) (hF111 : F111 < 0) :
    (∀ α > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
        StrictAntiOn (vStar α F13 F111 δ) (Ioc (lamH α F13) 0)) ∧
      ∀ lam ≤ 0, ∀ αmax > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
        StrictAntiOn (fun α => vStar α F13 F111 δ lam)
          {α | 0 < α ∧ α ≤ αmax ∧ lamH α F13 < lam}

/-- **The early-warning criterion** (Sadhu, Theorem 3.3). Let `F₁₃ > 0`, `F₁₁₁ < 0`, `H₃ < 0`
and `H₁₁ < 0`. For every small enough `δ > 0` — the thresholds depend on `δ`, as the source's
`λ_c(α) = λ̃_δ(α) + O(δ²)` does — there are `0 < α_c < α_s` and a level `λ_c(α)` in
`(λ_H(α), 0]` at which the separatrix closes into a periodic orbit, that is at which the
critical threshold `v*_α(λ_c(α))` is a crossing of the positive `v`-axis by a periodic orbit
of the frozen planar system, such that for every `α ∈ (α_c, α_s]` and every forward solution
of the three-dimensional normal form whose `u(0)` and `v(0)` are nonzero and small enough and
whose `w(0)` lies in `(λ_c(α), 0)`, the solution makes a Type II oscillation if and only if at
some time `τ⁺ > 0` it crosses the half-plane `u = 0` at a level `w(τ⁺) ∈ (λ_c(α), 0)` with
`v(τ⁺) > v*_α(w(τ⁺))`.

The lower bound `α_c` is the supremum of the unfolding values at most `α_s` whose frozen
planar solutions from small initial data never meet the singular canard, `CanardFree`, and the
level `λ_c(α)` is pinned by the property above. The upper bound `α_s` is not pinned: the page
describes it as the bound below which the Hopf cycle of the three-dimensional system stays the
unique attractor, which this module does not define, so the statement asserts its existence,
with `α_c < α_s` keeping the range of `α` nonempty.

Source: Sadhu (2021), Theorem 3.3. -/
theorem_wanted isTypeIIOscillation_iff (F13 F111 H3 H11 : ℝ) (hF13 : 0 < F13)
    (hF111 : F111 < 0) (hH3 : H3 < 0) (hH11 : H11 < 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ αc αs : ℝ,
      αc = sSup (CanardFree F13 F111 δ αs) ∧ 0 < αc ∧ αc < αs ∧ ∃ lamC : ℝ → ℝ,
      (∀ α ∈ Ioc αc αs, lamH α F13 < lamC α ∧ lamC α ≤ 0 ∧
        IsFrozenCycleCrossing α F13 F111 δ (lamC α) (vStar α F13 F111 δ (lamC α))) ∧
      ∀ α ∈ Ioc αc αs, ∃ ρ > 0, ∀ γ : ℝ → ℝ × ℝ × ℝ,
        IsIntegralCurveOn γ (fun _ => normalField α F13 F111 H3 H11 δ) (Ici 0) →
        (γ 0).1 ≠ 0 → |(γ 0).1| < ρ → (γ 0).2.1 ≠ 0 → |(γ 0).2.1| < ρ →
        lamC α < (γ 0).2.2 → (γ 0).2.2 < 0 →
        (IsTypeIIOscillation α F13 F111 δ γ ↔
          ∃ τ > 0, (γ τ).1 = 0 ∧ (γ τ).2.2 < 0 ∧ lamC α < (γ τ).2.2 ∧
            vStar α F13 F111 δ (γ τ).2.2 < (γ τ).2.1)

end WantedExt.Biology.PopulationDynamics.SingularHopfSeparatrixWanted
