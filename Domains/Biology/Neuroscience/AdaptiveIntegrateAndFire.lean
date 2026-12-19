/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonlinear bidimensional integrate-and-fire neurons

The nonlinear bidimensional integrate-and-fire neuron (the adaptive exponential, quartic and
related models) has the membrane potential `v` and the adaptation variable `w`:
`v' = F(v) - w + I(t)`, `w' = a (b v - w)`, with `a, b ≥ 0`, a nonlinearity `F` that is `C³`,
strictly convex, with `lim_{x → -∞} F'(x) ≤ 0` and `F(v) ≥ α v^{1 + ε}` for large `v`
(`IsSpikingNonlinearity`), and an input `I`. A spike is the finite-time blow-up of `v`, after
which `(v, w)` is reset.

## Main definitions

* `IsSpikingNonlinearity`, `HasQuadraticGrowth`, `IsSetting`: the assumptions on `F`, and the
  setting of the results (`a, b ≥ 0`, a continuous input `I`, a threshold `I*`).
* `spikingZone`: the set `Z*(I*, b) = {(v, w) | v > v₊(I*, b), w ≤ b v}`, `v₊` being the largest
  zero of `F(v) - b v + I*` (no condition on `v` if there is none).
* `IsSolution`: a solution on a time interval `[t₀, t₁)`.
* `euler`: the explicit Euler iterates with step `τ`.

## Main results

* `isSpikingNonlinearity_sq`: `F(v) = v²` satisfies the assumptions.
* `one_one_not_mem_spikingZone`, `two_one_mem_spikingZone`: the example of the page, for
  `F(v) = v²`, `a = b = 1`, `I* = 0`, shows that `v > v₊` has to be strict.

## References

* J. Touboul, *On the simulation of nonlinear bidimensional spiking neuron models*, Neural
  Computation 23 (2011), 1704–1742, <https://doi.org/10.1162/neco_a_00141>; the open copy is
  arXiv:1008.1954v2, <https://doi.org/10.48550/arXiv.1008.1954>, whose numbering is used:
  assumptions (A1) and (A2) and the remark on the quadratic model in Section 1, Definition 1 and
  Lemma 1 (the explicit Euler scheme) in Section 2.1.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire

open Set Filter Topology

/-- The assumptions on the **nonlinearity** `F`: it is `C³`, strictly convex, `F'(x)` has limit at
most `0` as `x → -∞` (for convex `F` the limit exists), and `F(v) ≥ α v^{1 + ε}` for large `v`, for
some `α, ε > 0`.

Source: Touboul (arXiv:1008.1954v2), Section 1, assumptions (A1) and (A2). -/
structure IsSpikingNonlinearity (F : ℝ → ℝ) : Prop where
  /-- `F` is `C³`. -/
  contDiff : ContDiff ℝ 3 F
  /-- `F` is strictly convex. -/
  strictConvexOn : StrictConvexOn ℝ univ F
  /-- `lim_{x → -∞} F'(x) ≤ 0`: `F'(x) ≤ ε` for `x` small enough, for every `ε > 0`. -/
  deriv_atBot : ∀ ε > 0, ∃ X : ℝ, ∀ x ≤ X, deriv F x ≤ ε
  /-- `F(v) ≥ α v^{1 + ε}` for large `v`, for some `α, ε > 0`. -/
  growth : ∃ α ε V : ℝ, 0 < α ∧ 0 < ε ∧ ∀ v ≥ V, α * v ^ (1 + ε) ≤ F v

/-- The **quadratic growth** `F(v) ≥ α v^{2 + ε}` for large `v`, for some `α, ε > 0`.

Source: Touboul (arXiv:1008.1954v2), Section 1 (the remark on the quadratic model). -/
def HasQuadraticGrowth (F : ℝ → ℝ) : Prop :=
  ∃ α ε V : ℝ, 0 < α ∧ 0 < ε ∧ ∀ v ≥ V, α * v ^ (2 + ε) ≤ F v

/-- The **setting** of the results: a nonlinearity `F` satisfying the assumptions, `a, b ≥ 0`, a
continuous input `I` and a threshold `I*`. The results assume `I ≥ I*` on the time interval of
the solution, or at the iteration times.

Source: Touboul (arXiv:1008.1954v2), Section 1 (assumptions (A1) and (A2)) and Section 2. -/
structure IsSetting (F : ℝ → ℝ) (a b : ℝ) (I : ℝ → ℝ) (Istar : ℝ) : Prop where
  /-- `F` satisfies the assumptions on the nonlinearity. -/
  F_spiking : IsSpikingNonlinearity F
  /-- `a ≥ 0`. -/
  a_nonneg : 0 ≤ a
  /-- `b ≥ 0`. -/
  b_nonneg : 0 ≤ b
  /-- The input is continuous. -/
  I_continuous : Continuous I

/-- The **spiking zone** `Z*(I*, b) = {(v, w) | v > v₊(I*, b), w ≤ b v}`, where `v₊(I*, b)` is the
largest zero of `F(v) - b v + I*` (the abscissa of the largest fixed point of the system with the
constant input `I*`; there is no condition on `v` if there is no zero). The inequality `v > v₊` is
strict.

Source: Touboul (arXiv:1008.1954v2), Section 2.1, Definition 1 (the strict inequality `v > v₊`
corrects the source, which allows `v = v₊`). -/
def spikingZone (F : ℝ → ℝ) (b Istar : ℝ) : Set (ℝ × ℝ) :=
  {x | x.2 ≤ b * x.1 ∧ ∀ u : ℝ, F u - b * u + Istar = 0 → u < x.1}

/-- A **solution** `(v, w)` of the system with the input `I` on the time interval `[t₀, t₁)`: `v`
and `w` are continuous there and have the right derivatives `F(v) - w + I(t)` and `a (b v - w)`.

Source: Touboul (arXiv:1008.1954v2), Section 1. -/
def IsSolution (F : ℝ → ℝ) (a b : ℝ) (I : ℝ → ℝ) (t₀ t₁ : ℝ) (v w : ℝ → ℝ) : Prop :=
  ContinuousOn v (Ico t₀ t₁) ∧ ContinuousOn w (Ico t₀ t₁) ∧
    ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt v (F (v t) - w t + I t) (Ici t) t ∧
      HasDerivWithinAt w (a * (b * v t - w t)) (Ici t) t

/-- The **explicit Euler iterates** with the step `τ` of the system with the input `I`, from the
state `x₀` at the time `t₀`: `v_{n+1} = v_n + τ (F(v_n) - w_n + I(t₀ + n τ))` and
`w_{n+1} = w_n + τ a (b v_n - w_n)`.

Source: Touboul (arXiv:1008.1954v2), Section 2.1 (the explicit Euler scheme of Lemma 1). -/
noncomputable def euler (F : ℝ → ℝ) (a b : ℝ) (I : ℝ → ℝ) (τ t₀ : ℝ) (x₀ : ℝ × ℝ) :
    ℕ → ℝ × ℝ
  | 0 => x₀
  | n + 1 =>
    ((euler F a b I τ t₀ x₀ n).1 + τ * (F (euler F a b I τ t₀ x₀ n).1 -
        (euler F a b I τ t₀ x₀ n).2 + I (t₀ + n * τ)),
      (euler F a b I τ t₀ x₀ n).2 +
        τ * (a * (b * (euler F a b I τ t₀ x₀ n).1 - (euler F a b I τ t₀ x₀ n).2)))

/-- The quadratic nonlinearity `F(v) = v²` satisfies the assumptions on `F`.

Source: Touboul (arXiv:1008.1954v2), Section 1 (derived here). -/
theorem isSpikingNonlinearity_sq : IsSpikingNonlinearity (fun v : ℝ => v ^ 2) where
  contDiff := contDiff_id.pow 2
  strictConvexOn := Even.strictConvexOn_pow (by norm_num) (by norm_num)
  deriv_atBot ε hε := ⟨min 0 (ε / 2), fun x hx => by
    have h : deriv (fun v : ℝ => v ^ 2) x = 2 * x := by
      simp
    rw [h]
    have := min_le_left (0 : ℝ) (ε / 2)
    have := min_le_right (0 : ℝ) (ε / 2)
    linarith⟩
  growth := ⟨1, 1 / 2, 1, one_pos, by norm_num, fun v hv => by
    calc (1 : ℝ) * v ^ ((1 : ℝ) + 1 / 2) ≤ v ^ (2 : ℝ) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
      _ = v ^ 2 := by exact_mod_cast Real.rpow_natCast v 2⟩

/-- For `F(v) = v²`, `b = 1` and `I* = 0`, the point `(1, 1)` is not in the spiking zone: `1` is
the largest zero `v₊` of `F(v) - v`, and `v > v₊` is strict.

Source: Touboul (arXiv:1008.1954v2), Section 2.1 (the example of the page). -/
theorem one_one_not_mem_spikingZone :
    ((1 : ℝ), (1 : ℝ)) ∉ spikingZone (fun v : ℝ => v ^ 2) 1 0 := by
  intro h
  have := h.2 1 (by norm_num)
  exact lt_irrefl _ this

/-- For `F(v) = v²`, `b = 1` and `I* = 0`, the point `(2, 1)` is in the spiking zone.

Source: Touboul (arXiv:1008.1954v2), Section 2.1 (derived here). -/
theorem two_one_mem_spikingZone :
    ((2 : ℝ), (1 : ℝ)) ∈ spikingZone (fun v : ℝ => v ^ 2) 1 0 := by
  refine ⟨by norm_num, fun u hu => ?_⟩
  have : u * (u - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h <;> nlinarith

end Domains.Biology.Neuroscience.AdaptiveIntegrateAndFire
