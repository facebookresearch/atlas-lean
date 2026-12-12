/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace MathlibExt.Economics.OneSidedUnsustainability

open Set Filter MeasureTheory
open scoped Topology

/-- Consumption (including amenities), net investment, and productive stocks. -/
structure EconomicPath (m n : ℕ) where
  consumption : ℝ → Fin m → ℝ
  investment : ℝ → Fin n → ℝ
  stocks : ℝ → Fin n → ℝ

/-- A smooth production boundary has local regular `C¹` sublevel descriptions. -/
def SmoothProduction {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ k z, z ∈ frontier (S k) →
    ∃ (f : ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ)
      (V : Set ((Fin m → ℝ) × (Fin n → ℝ))),
      IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ 1 f V ∧ f z = 0 ∧
        fderiv ℝ f z ≠ 0 ∧ ∀ w ∈ V, (w ∈ S k ↔ f w ≤ 0)

/-- A feasible admissible path starts at `k`, obeys stock evolution and production,
    has continuous consumption, and has absolutely integrable discounted utility.
    Derivatives at the starting time are right derivatives. -/
def Feasible {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ)
    (x : EconomicPath m n) : Prop :=
  x.stocks a = k ∧ ContinuousOn x.consumption (Ici a) ∧
    IntegrableOn (fun s => U (x.consumption s) * Real.exp (-ρ * (s - a))) (Ici a) ∧
    ∀ s ∈ Ici a,
      HasDerivWithinAt x.stocks (x.investment s) (Ici a) s ∧
        (x.consumption s, x.investment s) ∈ S (x.stocks s)

/-- Discounted utility of a continuation, using Lebesgue measure on `[a, ∞)`. -/
noncomputable def welfare {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (ρ a : ℝ) (x : EconomicPath m n) : ℝ :=
  ∫ s in Ici a, U (x.consumption s) * Real.exp (-ρ * (s - a))

/-- Utility floors attained along feasible continuations from the given stock. -/
def sustainableFloors {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ) : Set ℝ :=
  {u | ∃ x : EconomicPath m n, Feasible S U ρ a k x ∧
    ∀ s ∈ Ici a, u ≤ U (x.consumption s)}

/-- The current-value Hamiltonian of a path at time `s`, given investment prices `Ψ`:
    the utility of consumption plus net investment valued at `Ψ(s)`, that is
    `U(c(s)) + Ψ(s) · I(s)`, where `c` is the path's consumption and `I` its net investment. -/
def hamiltonian {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (x : EconomicPath m n) (Ψ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  U (x.consumption s) + Ψ s ⬝ᵥ x.investment s

/-- Real net investment of a path at time `s`: its net investment `I(s)` valued at the
    real investment prices `Q(s)`, that is `Q(s) · I(s)`. -/
def netInvestment {m n : ℕ} (x : EconomicPath m n)
    (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  Q s ⬝ᵥ x.investment s

/-- Green net national product of a path at time `s`: its consumption `c(s)` valued at
    the real consumption prices `P(s)` plus its real net investment, that is
    `P(s) · c(s) + Q(s) · I(s)`. -/
def greenNNP {m n : ℕ} (x : EconomicPath m n)
    (P : ℝ → Fin m → ℝ) (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  P s ⬝ᵥ x.consumption s + netInvestment x Q s

/-- **Nonpositive real net investment or nonpositive green NNP growth implies current
    utility above the maximum sustainable utility.** Consumption vectors lie in `ℝ^m`
    and stock vectors in `ℝ^n`; utility `U` is concave, nondecreasing and twice
    continuously differentiable; each production set `S(k)` is convex with a smooth
    boundary; the discount rate is `ρ > 0`. The path `x` starts at stock `K₀`, is
    feasible from its own stock at every time `a ≥ 0`, and maximizes discounted
    continuation utility among feasible paths from that stock at every `a ≥ 0`.
    Fix `t ≥ 0`. Assume jointly that the utility continuation on `[t, ∞)` is unique
    (every feasible continuation from `x`'s stock at `t` with the same welfare has the
    same utility at every `s ≥ t`) and not constant on `[t, ∞)`. Along the path, for
    `s ≥ 0`, the current-value Hamiltonian `H(s) = U(c(s)) + Ψ(s) · I(s)` satisfies
    `H'(s) = ρ Ψ(s) · I(s)`; real prices are `P(s) = ∇U(c(s)) / (λ(s) π(s))` and
    `Q(s) = Ψ(s) / (λ(s) π(s))` with `λ(s) > 0` and `π(s) > 0`; the Divisia condition
    `P'(s) · c(s) = 0` holds; the real interest rate is
    `R(s) = ρ - λ'(s)/λ(s) - π'(s)/π(s)`; and green NNP
    `Y(s) = P(s) · c(s) + Q(s) · I(s)` satisfies `Y'(s) = R(s) Q(s) · I(s)`. Assume
    further that `R(t) > 0`, that `H(s) e^(-ρ(s - t)) → 0` as `s → ∞`, and that the
    maximum sustainable utility `Um` at `t` (the largest floor at or above which some
    feasible continuation from `x`'s stock at `t` keeps utility at every `s ≥ t`) is
    attained. Then real net investment `Q(t) · I(t) ≤ 0`, or green NNP growth
    `Y'(t) ≤ 0`, implies `Um < U(c(t))`. Both tests include equality; no converse is
    asserted.

    Admissible paths have continuous consumption and absolutely integrable discounted
    utility. Time derivatives are within `[0, ∞)` (right derivatives at zero). Smooth
    production means a locally regular `C¹` boundary. Marginal utilities are
    coordinates of the Fréchet differential in the standard basis.

    Source: J. C. V. Pezzey, "One-sided sustainability tests with amenities, and
    changes in technology, trade and population", Journal of Environmental
    Economics and Management 48(1):613–631 (2004), Sections 2.1–2.2, Proposition 1,
    https://doi.org/10.1016/j.jeem.2003.10.002.

    Source: G. B. Asheim and M. L. Weitzman, "Does NNP growth indicate welfare
    improvement?", Economics Letters 73:233–239 (2001). -/
public theorem_wanted utility_gt_maximum_sustainable_of_nonpositive
    {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ : ℝ) (K₀ : Fin n → ℝ)
    (x : EconomicPath m n) (Ψ Q : ℝ → Fin n → ℝ)
    (P Pdot : ℝ → Fin m → ℝ) (lam π lamdot πdot R Ydot : ℝ → ℝ)
    (t Um : ℝ)
    (h_time : 0 ≤ t) (h_discount : 0 < ρ)
    (h_utility_concave : ConcaveOn ℝ univ U)
    (h_utility_monotone : Monotone U)
    (h_utility_smooth : ContDiff ℝ 2 U)
    (h_production_convex : ∀ k, Convex ℝ (S k))
    (h_production_smooth : SmoothProduction S)
    (h_initial : x.stocks 0 = K₀)
    (h_feasible : ∀ a, 0 ≤ a → Feasible S U ρ a (x.stocks a) x)
    (h_optimal : ∀ a, 0 ≤ a → ∀ y : EconomicPath m n,
      Feasible S U ρ a (x.stocks a) y → welfare U ρ a y ≤ welfare U ρ a x)
    (h_unique_nonconstant :
      (∀ y : EconomicPath m n, Feasible S U ρ t (x.stocks t) y →
        welfare U ρ t y = welfare U ρ t x →
          ∀ s ∈ Ici t, U (y.consumption s) = U (x.consumption s)) ∧
      ∃ s₁ ∈ Ici t, ∃ s₂ ∈ Ici t, U (x.consumption s₁) ≠ U (x.consumption s₂))
    (h_hamiltonian : ∀ s ∈ Ici 0,
      HasDerivWithinAt (hamiltonian U x Ψ)
        (ρ * (Ψ s ⬝ᵥ x.investment s)) (Ici 0) s)
    (h_positive_prices : ∀ s ∈ Ici 0, 0 < lam s ∧ 0 < π s)
    (h_consumption_prices : ∀ s ∈ Ici 0, ∀ j : Fin m,
      P s j = fderiv ℝ U (x.consumption s) (Pi.single j 1) / (lam s * π s))
    (h_investment_prices : ∀ s ∈ Ici 0, ∀ j : Fin n,
      Q s j = Ψ s j / (lam s * π s))
    (h_price_derivatives : ∀ s ∈ Ici 0,
      HasDerivWithinAt lam (lamdot s) (Ici 0) s ∧
      HasDerivWithinAt π (πdot s) (Ici 0) s ∧
      HasDerivWithinAt P (Pdot s) (Ici 0) s)
    (h_divisia : ∀ s ∈ Ici 0, Pdot s ⬝ᵥ x.consumption s = 0)
    (h_interest : ∀ s ∈ Ici 0, R s = ρ - lamdot s / lam s - πdot s / π s)
    (h_green_derivative : ∀ s ∈ Ici 0,
      HasDerivWithinAt (greenNNP x P Q) (Ydot s) (Ici 0) s)
    (h_green_identity : ∀ s ∈ Ici 0, Ydot s = R s * netInvestment x Q s)
    (h_maximum : IsGreatest (sustainableFloors S U ρ t (x.stocks t)) Um)
    (h_positive_interest : 0 < R t)
    (h_transversality : Tendsto
      (fun s => hamiltonian U x Ψ s * Real.exp (-ρ * (s - t))) atTop (𝓝 0))
    (h_test : netInvestment x Q t ≤ 0 ∨ Ydot t ≤ 0) :
    Um < U (x.consumption t)

end MathlibExt.Economics.OneSidedUnsustainability
