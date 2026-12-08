/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coupled SIRS–replicator model of adherence to a non-pharmaceutical intervention

Saad-Roy and Traulsen couple an SIRS epidemic in a population of constant size with the
replicator dynamics of adherence to a non-pharmaceutical intervention (NPI). `S` and `I` are the
susceptible and infected fractions, `R = 1 - S - I` the recovered (and vaccinated) one, and `x` the
share of adherers. The NPI lowers an adherer's transmission rate from `β` to `p β`, so the
epidemic's transmission rate is `b(x) β`, with the average factor `b(x) = p x + (1 - x)`. In the
game the NPI is symmetric: the transmission risk of an encounter is multiplied by `p` for each
adhering party, so that, with perceived risk `ξ` and cost `c`, non-adherers earn
`π_N = -β I ξ (1 - x) - p β I ξ x` and adherers `π_A = p π_N - c`. With vaccination of a fraction
`q` of births and of susceptibles at rate `ν` (`q = ν = 0` without vaccination), the model is

  `S' = μ (1 - q) - b(x) β S I - (μ + ν) S + δ (1 - S - I)`,
  `I' = b(x) β S I - (γ + μ) I`,
  `x' = x (1 - x) (π_A - π_N)`.

The last equation is the two-strategy replicator equation of the symmetric game with payoff matrix
`[[-β I ξ, -p β I ξ], [-p β I ξ - c, -p² β I ξ - c]]`, whose mean payoff is
`π̄ = (1 - x) π_N + x π_A`: `x (π_A - π̄) = x (1 - x) (π_A - π_N)`.

## Main definitions

* `IsSolution`: solutions of the model for `t ≥ 0`, with the factor `transmissionFactor` and the
  payoffs `payoffNonadherent`, `payoffAdherent` (the last three undocumented).

## Main results

* `exists_isSolution`: for nonnegative `β, γ, μ, δ, ν, p` and `0 ≤ q ≤ 1`, solutions starting in
  the feasible region `S, I ≥ 0`, `S + I ≤ 1`, `0 ≤ x ≤ 1` exist for all `t ≥ 0` and stay in it.
* `coupled_sirs_replicator_npi_adherence`: for `β, γ, μ > 0`, `δ ≥ 0`, `0 < p < 1`, `ξ, c > 0`
  and, with vaccination, `0 ≤ q ≤ 1`, `ν ≥ 0`: the replicator form of the adherence equation, the
  equilibria of the model with and without vaccination, and their stability: the disease-free
  equilibria and the threshold `R₀ = β / (γ + μ)` (`R₀ S⁰` with vaccination); the endemic
  equilibria with no and with full adherence; the partial-adherence equilibrium, which exists iff
  `0 < xₘ < 1`, depends on `c` and `ξ` only through `c / ξ`, and is then locally asymptotically
  stable while the other two endemic equilibria are unstable; and, for `R₀ > 1`, the stability of
  the no-adherence equilibrium exactly when `c / ξ` is at least
  `(R₀ - 1) (1 - p) (γ + μ) (μ + δ) / (γ + μ + δ)`, i.e. when `xₘ ≤ 0`.

## Implementation notes

States are triples `(S, I, x)` with the sup distance of `ℝ × ℝ × ℝ`. A state `E` is Lyapunov
stable for the solutions starting in a set `D` if solutions that start in `D` close enough to `E`
stay within any given distance of `E` for all `t ≥ 0`, and attracts them if those that start close
enough tend to `E`. Locally asymptotically stable means both for all solutions; unstable means not
Lyapunov stable for the solutions starting in the feasible region, the model's state space. The
statements are written out in full in `coupled_sirs_replicator_npi_adherence`.

Local asymptotic stability is Lyapunov's indirect method,
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`, with the
Jacobian shown Hurwitz by the strict Routh–Hurwitz test for cubics,
`MetaMathlibExt.routhHurwitzCubic_iff`. Instability is shown by escape: near the equilibrium, the
infected fraction, the adherence share or its complement grows exponentially along solutions that
start in the feasible region, which `exists_isSolution` provides. At the threshold the no-adherence
equilibrium `(S₀, I₀, 0)` is not hyperbolic, and its stability for `c / ξ` at or above the
threshold comes from the Lyapunov function
`W = (S + I - S₀ - I₀)² / 2 + γ (I - I₀)² / (2 β I₀) + γ S₀ x / (ξ β)`, whose derivative near the
equilibrium on the side `x ≥ 0` is at most `-((μ + δ) (S + I - S₀ - I₀)² + γ (I - I₀)² / 2 + κ x²)`
for some `κ > 0`. Existence uses `MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc` for a
field on the box `[0, 1]³` that agrees with the model where `S + I ≤ 1`, a region the solutions
do not leave.

## References

* C. M. Saad-Roy and A. Traulsen, "Dynamics in a behavioral–epidemiological model for individual
  adherence to a nonpharmaceutical intervention", Proc. Natl. Acad. Sci. USA 120 (2023)
  e2311584120, and its SI Appendix.
-/

@[expose] public section

open Set Filter Topology Real
open scoped Matrix

namespace Domains.Biology.Epidemiology.NPIAdherence

-- The factor `b(x) = p x + (1 - x)` by which an adherence share `x` scales transmission.
def transmissionFactor (p x : ℝ) : ℝ := p * x + (1 - x)

-- The payoff `π_N = -β I ξ (1 - x) - p β I ξ x` of a non-adherer.
def payoffNonadherent (β ξ p I x : ℝ) : ℝ := -(β * I * ξ * (1 - x)) - p * β * I * ξ * x

-- The payoff `π_A = p π_N - c` of an adherer.
def payoffAdherent (β ξ p c I x : ℝ) : ℝ := p * payoffNonadherent β ξ p I x - c

/-- **Solutions of the coupled SIRS–replicator adherence model.**
`IsSolution β γ μ δ p ξ c q ν S I x` says that the susceptible fraction `S`, the infected fraction
`I` and the adherence share `x` (with `R = 1 - S - I` the recovered and vaccinated fraction) have,
at every time `t ≥ 0`, the two-sided derivatives

  `S' = μ (1 - q) - b(x) β S I - (μ + ν) S + δ (1 - S - I)`,
  `I' = b(x) β S I - (γ + μ) I`,
  `x' = x (1 - x) (π_A - π_N)`,

where `b(x) = p x + (1 - x)` (`transmissionFactor`), `π_N = -β I ξ (1 - x) - p β I ξ x`
(`payoffNonadherent`) and `π_A = p π_N - c` (`payoffAdherent`). Here `β` is the transmission rate,
`γ` the recovery rate, `μ` the birth and death rate, `δ` the rate of waning immunity, `p` the
relative transmission rate of an adherer (whose transmission rate is `p β`; in the payoffs, each
adhering party in an encounter multiplies the risk by `p`), `ξ` the perceived risk of infection
and `c` the cost of adherence; a fraction `q` of births is vaccinated and susceptibles are
vaccinated at rate `ν`, and `q = ν = 0` is the model without vaccination. The parameters are
arbitrary real numbers, and no initial condition or range of values is imposed.

Source: C. M. Saad-Roy and A. Traulsen, Proc. Natl. Acad. Sci. USA 120 (2023) e2311584120, Model
Framework (eqs. 1, 2 and 3a–3c, with the payoffs) and Materials and Methods B (eqs. 7–10, with
`R = 1 - S - I`). -/
structure IsSolution (β γ μ δ p ξ c q ν : ℝ) (S I x : ℝ → ℝ) : Prop where
  /-- Unvaccinated births `μ (1 - q)` enter `S`; susceptibles are infected at per-capita rate
  `b(x) β I` and die or are vaccinated at rate `μ + ν`; recovered hosts lose immunity at rate
  `δ`. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S
    (μ * (1 - q) - transmissionFactor p (x t) * β * S t * I t - (μ + ν) * S t +
      δ * (1 - S t - I t)) t
  /-- New infections occur at rate `b(x) β S I`; infected hosts recover or die at per-capita
  rate `γ + μ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I
    (transmissionFactor p (x t) * β * S t * I t - (γ + μ) * I t) t
  /-- The adherence share follows `ẋ = x (1 - x) (π_A - π_N)`. -/
  hasDerivAt_adherence : ∀ t, 0 ≤ t → HasDerivAt x
    (x t * (1 - x t) *
      (payoffAdherent β ξ p c (I t) (x t) - payoffNonadherent β ξ p (I t) (x t))) t

/-! ### Equilibria -/

-- For any real parameters, the payoff difference is `π_A - π_N = (1 - p) ξ b(x) β I - c`.
private theorem payoff_sub (β ξ p c I x : ℝ) :
    payoffAdherent β ξ p c I x - payoffNonadherent β ξ p I x =
      (1 - p) * ξ * transmissionFactor p x * β * I - c := by
  simp only [payoffAdherent, payoffNonadherent, transmissionFactor]
  ring

-- For any real parameters, a constant triple is a solution exactly when the three right-hand
-- sides vanish there.
private theorem isSolution_const_iff {β γ μ δ p ξ c q ν S I x : ℝ} :
    IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => x) ↔
      μ * (1 - q) - transmissionFactor p x * β * S * I - (μ + ν) * S + δ * (1 - S - I) = 0 ∧
      transmissionFactor p x * β * S * I - (γ + μ) * I = 0 ∧
      x * (1 - x) * ((1 - p) * ξ * transmissionFactor p x * β * I - c) = 0 := by
  constructor
  · intro h
    refine ⟨((h.hasDerivAt_susceptible 0 le_rfl).unique (hasDerivAt_const 0 S)),
      ((h.hasDerivAt_infected 0 le_rfl).unique (hasDerivAt_const 0 I)), ?_⟩
    have := (h.hasDerivAt_adherence 0 le_rfl).unique (hasDerivAt_const 0 x)
    rwa [payoff_sub] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
    · rw [h1]; exact hasDerivAt_const t S
    · rw [h2]; exact hasDerivAt_const t I
    · rw [payoff_sub, h3]; exact hasDerivAt_const t x

-- For real parameters with `μ + ν + δ ≠ 0` and `c ≠ 0`, `(S, 0, x)` is an equilibrium iff
-- `S = Sf = (μ (1 - q) + δ) / (μ + ν + δ)` and `x = 0` or `x = 1`.
private theorem isSolution_const_diseaseFree_iff {β γ μ δ p ξ c q ν S x : ℝ}
    (hk : μ + ν + δ ≠ 0) (hc : c ≠ 0) :
    IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => 0) (fun _ => x) ↔
      S = (μ * (1 - q) + δ) / (μ + ν + δ) ∧ (x = 0 ∨ x = 1) := by
  rw [isSolution_const_iff]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨by rw [eq_div_iff hk]; linarith, ?_⟩
    have h3' : x * (1 - x) * c = 0 := by linarith
    rcases mul_eq_zero.1 h3' with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · exact absurd h hc
  · rintro ⟨hS, hx⟩
    refine ⟨?_, by ring, ?_⟩
    · rw [hS]; field_simp; ring
    · rcases hx with rfl | rfl <;> ring

-- For real parameters with `β ≠ 0` and `γ + μ + δ ≠ 0`, and for `I ≠ 0`, `(S, I, 0)` is an
-- equilibrium iff `S = (γ + μ) / β` and
-- `I = (μ (1 - q) + δ - (μ + ν + δ) (γ + μ) / β) / (γ + μ + δ)`.
private theorem isSolution_const_noAdherence_iff {β γ μ δ p ξ c q ν S I : ℝ} (hI : I ≠ 0)
    (hβ : β ≠ 0) (hg : γ + μ + δ ≠ 0) :
    IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => 0) ↔
      S = (γ + μ) / β ∧
        I = (μ * (1 - q) + δ - (μ + ν + δ) * ((γ + μ) / β)) / (γ + μ + δ) := by
  rw [isSolution_const_iff]
  simp only [transmissionFactor, mul_zero, zero_add, sub_zero, one_mul, zero_mul, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hS : β * S = γ + μ := by
      have : (β * S - (γ + μ)) * I = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI
    have hS' : S = (γ + μ) / β := by rw [eq_div_iff hβ]; linarith
    refine ⟨hS', ?_⟩
    rw [← hS', eq_div_iff hg]
    have : β * S * I = (γ + μ) * I := by rw [hS]
    linarith
  · rintro ⟨hS, hI'⟩
    have hS2 : β * S = γ + μ := by rw [hS]; field_simp
    have hI2 : (γ + μ + δ) * I = μ * (1 - q) + δ - (μ + ν + δ) * S := by
      rw [hI', ← hS]; field_simp
    constructor
    · have : β * S * I = (γ + μ) * I := by rw [hS2]
      linarith
    · rw [hS2]; ring

-- For real parameters with `p, β ≠ 0` and `γ + μ + δ ≠ 0`, and for `I ≠ 0`, `(S, I, 1)` is an
-- equilibrium iff `S = (γ + μ) / (p β)` and
-- `I = (μ (1 - q) + δ - (μ + ν + δ) (γ + μ) / (p β)) / (γ + μ + δ)`.
private theorem isSolution_const_fullAdherence_iff {β γ μ δ p ξ c q ν S I : ℝ} (hI : I ≠ 0)
    (hp : p ≠ 0) (hβ' : β ≠ 0) (hg : γ + μ + δ ≠ 0) :
    IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => 1) ↔
      S = (γ + μ) / (p * β) ∧
        I = (μ * (1 - q) + δ - (μ + ν + δ) * ((γ + μ) / (p * β))) / (γ + μ + δ) := by
  rw [isSolution_const_iff]
  simp only [transmissionFactor, mul_one, sub_self, add_zero, mul_zero, zero_mul, and_true]
  have hβ : p * β ≠ 0 := mul_ne_zero hp hβ'
  constructor
  · rintro ⟨h1, h2⟩
    have hS : p * β * S = γ + μ := by
      have : (p * β * S - (γ + μ)) * I = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI
    have hS' : S = (γ + μ) / (p * β) := by rw [eq_div_iff hβ]; linarith
    refine ⟨hS', ?_⟩
    rw [← hS', eq_div_iff hg]
    have : p * β * S * I = (γ + μ) * I := by rw [hS]
    linarith
  · rintro ⟨hS, hI'⟩
    have hS2 : p * β * S = γ + μ := by rw [hS]; field_simp
    have hI2 : (γ + μ + δ) * I = μ * (1 - q) + δ - (μ + ν + δ) * S := by
      rw [hI', ← hS]; field_simp
    constructor
    · have : p * β * S * I = (γ + μ) * I := by rw [hS2]
      linarith
    · rw [hS2]; ring

-- For real parameters with `β, c, ξ, 1 - p, γ + μ ≠ 0` and a nonzero denominator `d` below, and
-- for `I ≠ 0` and `0 < x < 1`, `(S, I, x)` is an equilibrium iff `I = (μ (1 - q) + δ) / d`,
-- `S = (1 - p) (γ + μ) ξ / c · I` and `x = (1 - (γ + μ) / (β S)) / (1 - p)`, where
-- `d = (1 - p) (γ + μ) (μ + ν + δ) ξ / c + γ + μ + δ`.
private theorem isSolution_const_partial_iff {β γ μ δ p ξ c q ν S I x : ℝ} (hI : I ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1) (hβ : β ≠ 0) (hc : c ≠ 0) (hξ : ξ ≠ 0) (hp : 1 - p ≠ 0)
    (hγμ : γ + μ ≠ 0)
    (hden : (1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ ≠ 0) :
    IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => x) ↔
      S = (1 - p) * (γ + μ) * ξ / c *
          ((μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ)) ∧
        I = (μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ) ∧
        x = 1 / (1 - p) * (1 - (γ + μ) / (β * S)) := by
  rw [isSolution_const_iff]
  have hx : x * (1 - x) ≠ 0 := mul_ne_zero hx0.ne' (by linarith)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hbS : transmissionFactor p x * β * S = γ + μ := by
      have : (transmissionFactor p x * β * S - (γ + μ)) * I = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI
    have hD : (1 - p) * ξ * transmissionFactor p x * β * I = c := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hx
      · linarith
    have hSc : S * c = (1 - p) * (γ + μ) * ξ * I := by
      rw [← hD, ← hbS]; ring
    have hS : S = (1 - p) * (γ + μ) * ξ / c * I := by
      field_simp; linarith
    have hIeq : I = (μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ) := by
      rw [eq_div_iff hden]
      have h1' : μ * (1 - q) - (γ + μ) * I - (μ + ν) * S + δ * (1 - S - I) = 0 := by
        have : transmissionFactor p x * β * S * I = (γ + μ) * I := by rw [hbS]
        linarith
      rw [hS] at h1'
      field_simp at h1' ⊢
      linarith
    have hβS : β * S ≠ 0 := by
      intro h0
      apply hγμ
      rw [← hbS, mul_assoc, h0, mul_zero]
    refine ⟨by rw [hS, hIeq], hIeq, ?_⟩
    have hb : transmissionFactor p x = (γ + μ) / (β * S) := by
      rw [eq_div_iff hβS]; linarith
    have h1x : 1 - (γ + μ) / (β * S) = (1 - p) * x := by
      rw [← hb, transmissionFactor]; ring
    rw [h1x]
    field_simp
  · rintro ⟨hS, hIeq, hxeq⟩
    have hK : (1 - p) * (γ + μ) * ξ / c ≠ 0 := by
      have := mul_ne_zero (mul_ne_zero hp hγμ) hξ
      exact div_ne_zero this hc
    have hS' : S = (1 - p) * (γ + μ) * ξ / c * I := by rw [hS, hIeq]
    have hSne : S ≠ 0 := by rw [hS']; exact mul_ne_zero hK hI
    have hβS : β * S ≠ 0 := mul_ne_zero hβ hSne
    have hb : transmissionFactor p x * β * S = γ + μ := by
      have h1x : transmissionFactor p x = 1 - (1 - p) * x := by
        rw [transmissionFactor]; ring
      have h2x : (1 - p) * x = 1 - (γ + μ) / (β * S) := by
        rw [hxeq]; field_simp
      rw [h1x, h2x]
      field_simp
      ring
    have hID : I * ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ) = μ * (1 - q) + δ := by
      rw [hIeq]; exact div_mul_cancel₀ _ hden
    have hI2 : (γ + μ + δ) * I = μ * (1 - q) + δ - (μ + ν + δ) * S := by
      rw [hS']; linear_combination hID
    refine ⟨?_, ?_, ?_⟩
    · have : transmissionFactor p x * β * S * I = (γ + μ) * I := by rw [hb]
      linarith
    · have : transmissionFactor p x * β * S * I = (γ + μ) * I := by rw [hb]
      linarith
    · have hD : (1 - p) * ξ * transmissionFactor p x * β * I - c = 0 := by
        have h' : (1 - p) * ξ * transmissionFactor p x * β * I * S =
            (1 - p) * ξ * (γ + μ) * I := by rw [← hb]; ring
        have hSc : S * c = (1 - p) * (γ + μ) * ξ * I := by rw [hS']; field_simp
        have : ((1 - p) * ξ * transmissionFactor p x * β * I - c) * S = 0 := by
          linear_combination h' - hSc
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hSne
      rw [hD, mul_zero]

/-! ### Feasible solutions -/

-- Proof-only: the model's field on `Fin 3 → ℝ` (coordinates `S, I, x`) with `S` replaced by
-- `min S (1 - I)` in the two infection terms; it agrees with the model's field where
-- `S + I ≤ 1`.
private def boxField (β γ μ δ p ξ c q ν : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![μ * (1 - q) - transmissionFactor p (X 2) * β * min (X 0) (1 - X 1) * X 1 - (μ + ν) * X 0 +
      δ * (1 - X 0 - X 1),
    transmissionFactor p (X 2) * β * min (X 0) (1 - X 1) * X 1 - (γ + μ) * X 1,
    X 2 * (1 - X 2) * ((1 - p) * ξ * transmissionFactor p (X 2) * β * X 1 - c)]

-- The box field is locally Lipschitz, for any real parameters.
private theorem locallyLipschitz_boxField (β γ μ δ p ξ c q ν : ℝ) :
    LocallyLipschitz (boxField β γ μ δ p ξ c q ν) := by
  let H : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun Y =>
    ![μ * (1 - q) - transmissionFactor p (Y.1 2) * β * Y.2 * Y.1 1 - (μ + ν) * Y.1 0 +
        δ * (1 - Y.1 0 - Y.1 1),
      transmissionFactor p (Y.1 2) * β * Y.2 * Y.1 1 - (γ + μ) * Y.1 1,
      Y.1 2 * (1 - Y.1 2) * ((1 - p) * ξ * transmissionFactor p (Y.1 2) * β * Y.1 1 - c)]
  have hH : ContDiff ℝ 1 H := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ 1 fun Y : (Fin 3 → ℝ) × ℝ => μ * (1 - q) -
        (p * Y.1 2 + (1 - Y.1 2)) * β * Y.2 * Y.1 1 - (μ + ν) * Y.1 0 + δ * (1 - Y.1 0 - Y.1 1)
      fun_prop
    · change ContDiff ℝ 1 fun Y : (Fin 3 → ℝ) × ℝ =>
        (p * Y.1 2 + (1 - Y.1 2)) * β * Y.2 * Y.1 1 - (γ + μ) * Y.1 1
      fun_prop
    · change ContDiff ℝ 1 fun Y : (Fin 3 → ℝ) × ℝ =>
        Y.1 2 * (1 - Y.1 2) * ((1 - p) * ξ * (p * Y.1 2 + (1 - Y.1 2)) * β * Y.1 1 - c)
      fun_prop
  have hφ : LocallyLipschitz fun X : Fin 3 → ℝ => (X, min (X 0) (1 - X 1)) :=
    LocallyLipschitz.id.prodMk
      ((LipschitzWith.eval (α := fun _ : Fin 3 => ℝ) 0).min
        ((LipschitzWith.const (1 : ℝ)).sub
          (LipschitzWith.eval (α := fun _ : Fin 3 => ℝ) 1))).locallyLipschitz
  have heq : boxField β γ μ δ p ξ c q ν =
      H ∘ fun X : Fin 3 → ℝ => (X, min (X 0) (1 - X 1)) := by
    funext X i
    fin_cases i <;> rfl
  rw [heq]
  exact hH.locallyLipschitz.comp hφ

/-- **Feasible solutions of the coupled SIRS–replicator adherence model.** For
`β, γ, μ, δ, ν ≥ 0`, `p ≥ 0`, `0 ≤ q ≤ 1` and any real `ξ, c`, every initial state with
`S₀, I₀ ≥ 0`, `S₀ + I₀ ≤ 1` and `0 ≤ x₀ ≤ 1` is the value at `t = 0` of a solution of the model
(`IsSolution`) that stays in this feasible region for all `t ≥ 0`.

Source: standard; not stated in the cited source (C. M. Saad-Roy and A. Traulsen, Proc. Natl.
Acad. Sci. USA 120 (2023) e2311584120). -/
theorem exists_isSolution {β γ μ δ p ξ c q ν : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ)
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hν : 0 ≤ ν) {S₀ I₀ x₀ : ℝ}
    (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hSI₀ : S₀ + I₀ ≤ 1) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ ≤ 1) :
    ∃ S I x : ℝ → ℝ, S 0 = S₀ ∧ I 0 = I₀ ∧ x 0 = x₀ ∧ IsSolution β γ μ δ p ξ c q ν S I x ∧
      ∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ S t + I t ≤ 1 ∧ 0 ≤ x t ∧ x t ≤ 1 := by
  set G := boxField β γ μ δ p ξ c q ν with hG
  obtain ⟨K, hK⟩ := (locallyLipschitz_boxField β γ μ δ p ξ c q ν).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1))
  have hb : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ transmissionFactor p y := fun y hy0 hy1 => by
    simp only [transmissionFactor]; nlinarith
  have hin : ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
      (y i = (0 : Fin 3 → ℝ) i → 0 ≤ G y i) ∧ (y i = (1 : Fin 3 → ℝ) i → G y i ≤ 0) := by
    intro y hy i
    have h0 : ∀ j, 0 ≤ y j := fun j => hy.1 j
    have h1 : ∀ j, y j ≤ 1 := fun j => hy.2 j
    have hb2 := hb (y 2) (h0 2) (h1 2)
    fin_cases i
    · change (y 0 = 0 → 0 ≤ G y 0) ∧ (y 0 = 1 → G y 0 ≤ 0)
      refine ⟨fun hy0 => ?_, fun hy0 => ?_⟩
      · have hmin : min (y 0) (1 - y 1) = 0 := by
          rw [hy0]; exact min_eq_left (by linarith [h1 1])
        simp only [hG, boxField, Matrix.cons_val_zero]
        rw [hmin, hy0]
        nlinarith [h1 1]
      · have hmin : min (y 0) (1 - y 1) = 1 - y 1 := by
          rw [hy0]; exact min_eq_right (by linarith [h0 1])
        simp only [hG, boxField, Matrix.cons_val_zero]
        rw [hmin, hy0]
        nlinarith [mul_nonneg (mul_nonneg hb2 hβ) (mul_nonneg (sub_nonneg.2 (h1 1)) (h0 1)),
          h0 1, mul_nonneg hμ hq0]
    · change (y 1 = 0 → 0 ≤ G y 1) ∧ (y 1 = 1 → G y 1 ≤ 0)
      refine ⟨fun hy1 => ?_, fun hy1 => ?_⟩
      · simp [hG, boxField, hy1]
      · have hmin : min (y 0) (1 - y 1) = 0 := by
          rw [hy1, sub_self]; exact min_eq_right (h0 0)
        simp only [hG, boxField, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hmin, hy1]
        nlinarith
    · change (y 2 = 0 → 0 ≤ G y 2) ∧ (y 2 = 1 → G y 2 ≤ 0)
      refine ⟨fun hy2 => ?_, fun hy2 => ?_⟩
      · simp [hG, boxField, hy2]
      · simp [hG, boxField, hy2]
  have hmem : ![S₀, I₀, x₀] ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  obtain ⟨X, hX0, hXbox, hX⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc zero_le_one hK hin 0 hmem
  have hcomp : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => X s i) (G (X t) i) t :=
    fun t ht i => hasDerivAt_pi.1 (hX t ht) i
  have hbox : ∀ t, 0 ≤ t → ∀ i, 0 ≤ X t i ∧ X t i ≤ 1 :=
    fun t ht i => ⟨(hXbox t ht).1 i, (hXbox t ht).2 i⟩
  -- `M = 1 - S - I` satisfies `M' ≥ -(μ + ν + δ) M`, so it stays nonnegative.
  have hM : ∀ t, 0 ≤ t → X t 0 + X t 1 ≤ 1 := by
    intro t ht
    have hu : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r => X r 0 + X r 1 - 1)
        (G (X s) 0 + G (X s) 1) (Ici 0) s := fun s hs =>
      (((hcomp s hs 0).add (hcomp s hs 1)).sub_const 1).hasDerivWithinAt
    have hle := le_exp_mul_of_hasDerivWithinAt_Ici
      (a := μ + ν + δ) hu (fun s hs => by
        have h1 := hbox s hs 1
        simp only [hG, boxField, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [mul_nonneg hμ hq0, mul_nonneg hν (sub_nonneg.2 h1.2), mul_nonneg hγ h1.1]) ht
    have h0 : X 0 0 + X 0 1 - 1 ≤ 0 := by
      rw [hX0]; simp; linarith
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (-(μ + ν + δ) * t)).le h0
    linarith
  refine ⟨fun t => X t 0, fun t => X t 1, fun t => X t 2, by simp [hX0], by simp [hX0],
    by simp [hX0], ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩,
    fun t ht => ⟨(hbox t ht 0).1, (hbox t ht 1).1, hM t ht, (hbox t ht 2).1, (hbox t ht 2).2⟩⟩
  · have hmin : min (X t 0) (1 - X t 1) = X t 0 := min_eq_left (by linarith [hM t ht])
    have := hcomp t ht 0
    simp only [hG, boxField, Matrix.cons_val_zero, hmin] at this
    exact this
  · have hmin : min (X t 0) (1 - X t 1) = X t 0 := min_eq_left (by linarith [hM t ht])
    have := hcomp t ht 1
    simp only [hG, boxField, Matrix.cons_val_one, Matrix.cons_val_zero, hmin] at this
    exact this
  · have := hcomp t ht 2
    simp only [hG, boxField] at this
    rw [payoff_sub]
    simpa using this

/-! ### Linearization -/

-- Proof-only: the model's field on `Fin 3 → ℝ` (coordinates `S, I, x`).
private def field (β γ μ δ p ξ c q ν : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![μ * (1 - q) - transmissionFactor p (X 2) * β * X 0 * X 1 - (μ + ν) * X 0 +
      δ * (1 - X 0 - X 1),
    transmissionFactor p (X 2) * β * X 0 * X 1 - (γ + μ) * X 1,
    X 2 * (1 - X 2) * ((1 - p) * ξ * transmissionFactor p (X 2) * β * X 1 - c)]

-- Proof-only: the Jacobian matrix of `field` at `(S, I, x)`, for any real parameters.
private def jacobian (β γ μ δ p ξ c ν S I x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(transmissionFactor p x * β * I) - (μ + ν) - δ, -(transmissionFactor p x * β * S) - δ,
      (1 - p) * β * S * I;
    transmissionFactor p x * β * I, transmissionFactor p x * β * S - (γ + μ),
      -((1 - p) * β * S * I);
    0, x * (1 - x) * ((1 - p) * ξ * transmissionFactor p x * β),
      (1 - 2 * x) * ((1 - p) * ξ * transmissionFactor p x * β * I - c) -
        x * (1 - x) * ((1 - p) ^ 2 * ξ * β * I)]

-- For any real parameters, `field` is differentiable at every point, with Jacobian `jacobian`.
private theorem hasFDerivAt_field (β γ μ δ p ξ c q ν : ℝ) (X : Fin 3 → ℝ) :
    HasFDerivAt (field β γ μ δ p ξ c q ν)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (jacobian β γ μ δ p ξ c ν (X 0) (X 1) (X 2)))) X := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) X
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) X
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) X
  have hb : HasFDerivAt (fun Y : Fin 3 → ℝ => p * Y 2 + (1 - Y 2))
      (p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) X := by
    convert (h2.const_mul p).add (h2.const_sub 1) using 1
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun Y : Fin 3 → ℝ => μ * (1 - q) - (p * Y 2 + (1 - Y 2)) * β * Y 0 * Y 1 -
      (μ + ν) * Y 0 + δ * (1 - Y 0 - Y 1)) _ X
    convert ((((((hb.mul_const β).mul h0).mul h1).const_sub (μ * (1 - q))).sub
      (h0.const_mul (μ + ν))).add ((h0.const_sub 1).sub h1 |>.const_mul δ)) using 1
    ext v
    simp [jacobian, transmissionFactor, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · change HasFDerivAt (fun Y : Fin 3 → ℝ => (p * Y 2 + (1 - Y 2)) * β * Y 0 * Y 1 -
      (γ + μ) * Y 1) _ X
    convert (((hb.mul_const β).mul h0).mul h1).sub (h1.const_mul (γ + μ)) using 1
    ext v
    simp [jacobian, transmissionFactor, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring
  · change HasFDerivAt (fun Y : Fin 3 → ℝ => Y 2 * (1 - Y 2) *
      ((1 - p) * ξ * (p * Y 2 + (1 - Y 2)) * β * Y 1 - c)) _ X
    convert (h2.mul (h2.const_sub 1)).mul
      ((((hb.const_mul ((1 - p) * ξ)).mul_const β).mul h1).sub_const c) using 1
    ext v
    simp [jacobian, transmissionFactor, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    ring

-- Proof-only: the strict Routh–Hurwitz test for a real `3 × 3` matrix `A`: if `-tr A > 0`,
-- `-det A > 0` and `-det A < (-tr A) M`, where `M` is the sum of the principal `2 × 2` minors of
-- `A`, then `A` is Hurwitz.
private theorem isHurwitz_of_routhHurwitz (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h₂ : 0 < -(A 0 0 + A 1 1 + A 2 2)) (h₀ : 0 < -A.det)
    (h₁ : -A.det < -(A 0 0 + A 1 1 + A 2 2) *
      (A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1))) :
    A.IsHurwitz := by
  intro z hz
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_three] at hz
  have hroot : z ^ 3 + ((-(A 0 0 + A 1 1 + A 2 2) : ℝ) : ℂ) * z ^ 2 +
      ((A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) : ℝ) : ℂ) * z + ((-A.det : ℝ) : ℂ) = 0 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.algebraMap_matrix_apply] at hz
    push_cast
    linear_combination hz
  exact (MetaMathlibExt.routhHurwitzCubic_iff _ _ _).2 ⟨h₂, h₀, h₁⟩ z hroot

-- The sup distance on `ℝ × ℝ × ℝ` is the sup norm on `Fin 3 → ℝ`.
private theorem dist_eq_norm_vec (a b c a' b' c' : ℝ) :
    dist (a, b, c) (a', b', c') = ‖![a, b, c] - ![a', b', c']‖ := by
  have hd : dist (a, b, c) (a', b', c') = max |a - a'| (max |b - b'| |c - c'|) := by
    simp [Prod.dist_eq, Real.dist_eq]
  rw [hd]
  apply le_antisymm
  · refine max_le ?_ (max_le ?_ ?_)
    · simpa using norm_le_pi_norm (![a, b, c] - ![a', b', c']) 0
    · simpa using norm_le_pi_norm (![a, b, c] - ![a', b', c']) 1
    · simpa using norm_le_pi_norm (![a, b, c] - ![a', b', c']) 2
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i <;> simp [Real.norm_eq_abs]

-- Along a solution (any real parameters), `t ↦ (S t, I t, x t)` solves `X' = field X` at every
-- `t ≥ 0`.
private theorem IsSolution.hasDerivAt_vec {β γ μ δ p ξ c q ν : ℝ} {S I x : ℝ → ℝ}
    (h : IsSolution β γ μ δ p ξ c q ν S I x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => ![S s, I s, x s]) (field β γ μ δ p ξ c q ν ![S t, I t, x t]) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [field] using h.hasDerivAt_susceptible t ht
  · simpa [field] using h.hasDerivAt_infected t ht
  · have := h.hasDerivAt_adherence t ht
    rw [payoff_sub] at this
    simpa [field] using this

-- Proof-only (any real parameters): an equilibrium at which the Jacobian is Hurwitz is
-- Lyapunov stable and attracts every solution that starts close enough to it (Lyapunov's
-- indirect method, `globalSolution_decay_of_hasFDerivAt`).
private theorem stable_of_isHurwitz {β γ μ δ p ξ c q ν S₀ I₀ x₀ : ℝ}
    (heq : IsSolution β γ μ δ p ξ c q ν (fun _ => S₀) (fun _ => I₀) (fun _ => x₀))
    (hH : (jacobian β γ μ δ p ξ c ν S₀ I₀ x₀).IsHurwitz) :
    (∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      dist (S 0, I 0, x 0) (S₀, I₀, x₀) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, I₀, x₀) < ε) ∧
    ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      dist (S 0, I 0, x 0) (S₀, I₀, x₀) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (S₀, I₀, x₀)) := by
  have hf : field β γ μ δ p ξ c q ν ![S₀, I₀, x₀] = 0 := by
    obtain ⟨h1, h2, h3⟩ := isSolution_const_iff.1 heq
    funext i
    fin_cases i <;> simp [field, h1, h2, h3]
  have hJ := hasFDerivAt_field β γ μ δ p ξ c q ν ![S₀, I₀, x₀]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hJ
  obtain ⟨δ₀, C, α, hδ₀, hC, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf hJ hH
  have key : ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      dist (S 0, I 0, x 0) (S₀, I₀, x₀) < δ₀ → ∀ t, 0 ≤ t →
        dist (S t, I t, x t) (S₀, I₀, x₀) ≤
          C * exp (-(α * t)) * dist (S 0, I 0, x 0) (S₀, I₀, x₀) := by
    intro S I x h h0 t ht
    rw [dist_eq_norm_vec] at h0 ⊢
    rw [dist_eq_norm_vec]
    exact hdecay (fun s => ![S s, I s, x s]) (fun s hs => h.hasDerivAt_vec hs) h0 t ht
  refine ⟨fun ε hε => ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC), fun S I x h h0 t ht => ?_⟩,
    δ₀, hδ₀, fun S I x h h0 => ?_⟩
  · have h1 := key S I x h (h0.trans_le (min_le_left _ _)) t ht
    have hexp : exp (-(α * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have h2 : dist (S 0, I 0, x 0) (S₀, I₀, x₀) < ε / C := h0.trans_le (min_le_right _ _)
    calc dist (S t, I t, x t) (S₀, I₀, x₀)
        ≤ C * exp (-(α * t)) * dist (S 0, I 0, x 0) (S₀, I₀, x₀) := h1
      _ ≤ C * 1 * dist (S 0, I 0, x 0) (S₀, I₀, x₀) := by gcongr
      _ < C * 1 * (ε / C) := by gcongr
      _ = ε := by field_simp
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun t => C * exp (-(α * t)) * dist (S 0, I 0, x 0) (S₀, I₀, x₀))
        atTop (𝓝 0) := by
      have he : Tendsto (fun t => exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (he.const_mul C).mul_const (dist (S 0, I 0, x 0) (S₀, I₀, x₀))
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact key S I x h h0 t ht

-- Proof-only: the matrix `[[d₁, u, 0], [0, d₂, 0], [0, 0, d₃]]` (the shape of the Jacobian at a
-- disease-free equilibrium) with `d₁, d₂, d₃ < 0` is Hurwitz.
private theorem isHurwitz_diseaseFree {d₁ d₂ d₃ u : ℝ} (h₁ : d₁ < 0) (h₂ : d₂ < 0) (h₃ : d₃ < 0) :
    (!![d₁, u, 0; 0, d₂, 0; 0, 0, d₃] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  apply isHurwitz_of_routhHurwitz <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  · linarith
  · nlinarith [mul_pos (mul_pos_of_neg_of_neg h₁ h₂) (neg_pos.2 h₃)]
  · nlinarith [mul_pos (mul_pos_of_neg_of_neg (add_neg h₁ h₂) (add_neg h₁ h₃))
      (neg_pos.2 (add_neg h₂ h₃))]

-- Proof-only: the matrix `[[-a - m, -g, e], [a, 0, -e], [0, f, -h]]` with `a, g, e, f, h > 0` and
-- `m ≥ 0` (the Jacobian at a partial-adherence equilibrium) is Hurwitz.
private theorem isHurwitz_partial {a m g e f h : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hg : 0 < g)
    (he : 0 < e) (hf : 0 < f) (hh : 0 < h) :
    (!![-a - m, -g, e; a, 0, -e; 0, f, -h] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  apply isHurwitz_of_routhHurwitz <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg hm he.le) hf.le, mul_pos (mul_pos ha hg) hh]
  · nlinarith [mul_pos (mul_pos ha he) hf, mul_pos (mul_pos ha ha) hh,
      mul_nonneg (mul_nonneg ha.le hm) hh.le, mul_pos (mul_pos ha ha) hg,
      mul_nonneg (mul_nonneg hm hm) hh.le, mul_nonneg (mul_nonneg ha.le hm) hg.le,
      mul_pos (mul_pos hh he) hf, mul_pos (mul_pos ha hh) hh,
      mul_nonneg (mul_nonneg hm hh.le) hh.le]

/-! ### Instability by escape -/

-- Proof-only: if `u' ≥ κ u` on `[0, ∞)` with `κ > 0` and `u 0 > 0`, then for every real `r`,
-- `u t ≥ r` for some `t ≥ 0`.
private theorem exists_le_of_growth {u u' : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hu0 : 0 < u 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t) (hg : ∀ t, 0 ≤ t → κ * u t ≤ u' t) (r : ℝ) :
    ∃ t, 0 ≤ t ∧ r ≤ u t := by
  have hle : ∀ t, 0 ≤ t → exp (κ * t) * u 0 ≤ u t := by
    intro t ht
    have := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => -u s) (u' := fun s => -u' s)
      (a := -κ) (fun s hs => (hd s hs).neg.hasDerivWithinAt)
      (fun s hs => by nlinarith [hg s hs]) ht
    simp only [neg_neg, mul_neg] at this
    linarith
  set t := max 0 (r / (κ * u 0)) with htdef
  have ht : 0 ≤ t := le_max_left _ _
  refine ⟨t, ht, ?_⟩
  have h1 := hle t ht
  have h2 : (1 + κ * t) * u 0 ≤ exp (κ * t) * u 0 :=
    mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (κ * t)]) hu0.le
  have h3 : r ≤ κ * t * u 0 := by
    have : r / (κ * u 0) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (mul_pos hκ hu0)] at this
    linarith
  nlinarith

-- Proof-only (any real parameters): escape. If for every `η > 0` some solution starting in the
-- feasible region within `η` of `E` carries a function `u` with `u 0 > 0`, `u' ≥ κ u` (`κ > 0`)
-- and `u ≤ dist (S, I, x) E` at every time at which the solution is within `r > 0` of `E`, then
-- `E` is not Lyapunov stable for the solutions starting in the feasible region.
private theorem not_stable_of_escape {β γ μ δ p ξ c q ν : ℝ} {E : ℝ × ℝ × ℝ} {r κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ)
    (hsol : ∀ η > 0, ∃ S I x u u' : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x ∧
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) ∧
      dist (S 0, I 0, x 0) E < η ∧ 0 < u 0 ∧ (∀ t, 0 ≤ t → HasDerivAt u (u' t) t) ∧
      ∀ t, 0 ≤ t → dist (S t, I t, x t) E < r →
        κ * u t ≤ u' t ∧ u t ≤ dist (S t, I t, x t) E) :
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) E < η → ∀ t, 0 ≤ t → dist (S t, I t, x t) E < ε := by
  intro hstab
  obtain ⟨η, hη, hηr⟩ := hstab r hr
  obtain ⟨S, I, x, u, u', hS, hfeas, hdist, hu0, hd, hgrow⟩ := hsol η hη
  have hin := hηr S I x hS hfeas hdist
  obtain ⟨t, ht, hrt⟩ := exists_le_of_growth hκ hu0 hd (fun t ht => (hgrow t ht (hin t ht)).1) r
  linarith [(hgrow t ht (hin t ht)).2, hin t ht]

-- `|a - a'|`, `|b - b'|` and `|c - c'|` are at most the sup distance of the triples.
private theorem abs_sub_le_dist (a b c a' b' c' : ℝ) :
    |a - a'| ≤ dist (a, b, c) (a', b', c') ∧ |b - b'| ≤ dist (a, b, c) (a', b', c') ∧
      |c - c'| ≤ dist (a, b, c) (a', b', c') := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

-- Proof-only (`β, γ, μ, δ, ν ≥ 0`, `p ≥ 0`, `0 ≤ q ≤ 1`, any real `ξ, c`): if `S₀, I₀ ≥ 0`,
-- `S₀ + I₀ ≤ 1` and the payoff difference `(1 - p) ξ β I₀ - c` of the point `(S₀, I₀, 0)` is
-- positive, adherence grows near it, so `(S₀, I₀, 0)` is not Lyapunov stable for the solutions
-- starting in the feasible region.
private theorem not_stable_of_adherence_grows {β γ μ δ p ξ c q ν S₀ I₀ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hν : 0 ≤ ν) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hSI₀ : S₀ + I₀ ≤ 1)
    (hD : 0 < (1 - p) * ξ * β * I₀ - c) :
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (S₀, I₀, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, I₀, 0) < ε := by
  set D₀ := (1 - p) * ξ * β * I₀ - c
  let g : ℝ × ℝ × ℝ → ℝ := fun X => (1 - p) * ξ * transmissionFactor p X.2.2 * β * X.2.1 - c
  have hg : Continuous g := by simp only [g, transmissionFactor]; fun_prop
  have hgE : D₀ / 2 < g (S₀, I₀, 0) := by simp [g, transmissionFactor, D₀]; linarith
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (lt_mem_nhds hgE))
  set r := min r₁ (1 / 2) with hrdef
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  refine not_stable_of_escape (r := r) (κ := D₀ / 4) hr (by linarith) fun η hη => ?_
  set η' := min (η / 2) (r / 2) with hη'def
  have hη' : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'1 : η' ≤ 1 := (min_le_right _ _).trans (by linarith [min_le_right r₁ (1 / 2 : ℝ)])
  obtain ⟨S, I, x, hS0, hI0, hx0, hsol, hfeas⟩ :=
    exists_isSolution hβ hγ hμ hδ hp hq0 hq1 hν hS₀ hI₀ hSI₀ hη'.le hη'1 (ξ := ξ) (c := c)
  refine ⟨S, I, x, x, _, hsol, ?_, ?_, by rw [hx0]; exact hη', hsol.hasDerivAt_adherence, ?_⟩
  · rw [hS0, hI0, hx0]; exact ⟨hS₀, hI₀, hSI₀, hη'.le, hη'1⟩
  · rw [hS0, hI0, hx0]
    have : dist (S₀, I₀, η') (S₀, I₀, (0 : ℝ)) = η' := by
      simp [Prod.dist_eq, abs_of_pos hη', hη'.le]
    rw [this]
    exact (min_le_left _ _).trans_lt (by linarith)
  · intro t ht hdt
    obtain ⟨-, -, -, hxt0, -⟩ := hfeas t ht
    have hxt : |x t - 0| ≤ dist (S t, I t, x t) (S₀, I₀, 0) := (abs_sub_le_dist _ _ _ _ _ _).2.2
    rw [sub_zero, abs_of_nonneg hxt0] at hxt
    have hxr : x t < 1 / 2 := by
      linarith [min_le_right r₁ (1 / 2 : ℝ)]
    have hgt := hball (hdt.trans_le (min_le_left _ _))
    simp only [g] at hgt
    refine ⟨?_, hxt⟩
    rw [payoff_sub]
    nlinarith [mul_nonneg hxt0 (sub_nonneg.2 hxr.le)]

-- Proof-only (`β, γ, μ, δ, ν ≥ 0`, `p ≥ 0`, `0 ≤ q ≤ 1`, any real `ξ, c`): if `S₀, I₀ ≥ 0`,
-- `S₀ + I₀ ≤ 1` and the payoff difference `(1 - p) ξ p β I₀ - c` of the point `(S₀, I₀, 1)` is
-- negative, adherence falls near it, so `(S₀, I₀, 1)` is not Lyapunov stable for the solutions
-- starting in the feasible region.
private theorem not_stable_of_adherence_falls {β γ μ δ p ξ c q ν S₀ I₀ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hν : 0 ≤ ν) (hS₀ : 0 ≤ S₀) (hI₀ : 0 ≤ I₀) (hSI₀ : S₀ + I₀ ≤ 1)
    (hD : (1 - p) * ξ * p * β * I₀ - c < 0) :
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (S₀, I₀, 1) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, I₀, 1) < ε := by
  set D₁ := (1 - p) * ξ * p * β * I₀ - c
  let g : ℝ × ℝ × ℝ → ℝ := fun X => (1 - p) * ξ * transmissionFactor p X.2.2 * β * X.2.1 - c
  have hg : Continuous g := by simp only [g, transmissionFactor]; fun_prop
  have hgE : g (S₀, I₀, 1) < D₁ / 2 := by simp [g, transmissionFactor, D₁]; linarith
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (gt_mem_nhds hgE))
  set r := min r₁ (1 / 2) with hrdef
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  refine not_stable_of_escape (r := r) (κ := -D₁ / 4) hr (by linarith) fun η hη => ?_
  set η' := min (η / 2) (r / 2) with hη'def
  have hη' : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'1 : η' ≤ 1 := (min_le_right _ _).trans (by linarith [min_le_right r₁ (1 / 2 : ℝ)])
  obtain ⟨S, I, x, hS0, hI0, hx0, hsol, hfeas⟩ :=
    exists_isSolution hβ hγ hμ hδ hp hq0 hq1 hν hS₀ hI₀ hSI₀ (by linarith : (0 : ℝ) ≤ 1 - η')
      (by linarith : 1 - η' ≤ 1) (ξ := ξ) (c := c)
  refine ⟨S, I, x, fun t => 1 - x t, fun t => -(x t * (1 - x t) *
      (payoffAdherent β ξ p c (I t) (x t) - payoffNonadherent β ξ p (I t) (x t))), hsol, ?_, ?_,
    by simp only [hx0]; linarith, fun t ht => (hsol.hasDerivAt_adherence t ht).const_sub 1, ?_⟩
  · rw [hS0, hI0, hx0]; exact ⟨hS₀, hI₀, hSI₀, by linarith, by linarith⟩
  · rw [hS0, hI0, hx0]
    have : dist (S₀, I₀, 1 - η') (S₀, I₀, (1 : ℝ)) = η' := by
      simp [Prod.dist_eq, abs_of_pos hη', hη'.le]
    rw [this]
    exact (min_le_left _ _).trans_lt (by linarith)
  · intro t ht hdt
    obtain ⟨-, -, -, -, hxt1⟩ := hfeas t ht
    have hxt : |x t - 1| ≤ dist (S t, I t, x t) (S₀, I₀, 1) := (abs_sub_le_dist _ _ _ _ _ _).2.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxt1)] at hxt
    have hxr : 1 / 2 < x t := by
      linarith [min_le_right r₁ (1 / 2 : ℝ)]
    have hgt := hball (hdt.trans_le (min_le_left _ _))
    simp only [g] at hgt
    refine ⟨?_, hxt⟩
    beta_reduce
    rw [payoff_sub]
    nlinarith [mul_nonneg (sub_nonneg.2 hxt1) (by linarith : (0 : ℝ) ≤ x t - 1 / 2)]

-- Proof-only (`β, γ, μ, δ, ν ≥ 0`, `p ≥ 0`, `0 ≤ q ≤ 1`, any real `ξ, c`): if `0 < S₀ ≤ 1` and
-- the infection growth rate `β S₀ - (γ + μ)` at `(S₀, 0, 0)` is positive, infection grows near
-- it, so `(S₀, 0, 0)` is not Lyapunov stable for the solutions starting in the feasible region.
private theorem not_stable_of_infection_grows {β γ μ δ p ξ c q ν S₀ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hS₁ : S₀ ≤ 1) (hR : 0 < β * S₀ - (γ + μ)) :
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (S₀, 0, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, 0, 0) < ε := by
  set G₀ := β * S₀ - (γ + μ)
  let g : ℝ × ℝ × ℝ → ℝ := fun X => transmissionFactor p X.2.2 * β * X.1 - (γ + μ)
  have hg : Continuous g := by simp only [g, transmissionFactor]; fun_prop
  have hgE : G₀ / 2 < g (S₀, 0, 0) := by simp [g, transmissionFactor, G₀]; linarith
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (lt_mem_nhds hgE))
  refine not_stable_of_escape (r := r₁) (κ := G₀ / 2) hr₁ (by linarith) fun η hη => ?_
  set η' := min (η / 2) (S₀ / 2) with hη'def
  have hη' : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'S : η' ≤ S₀ / 2 := min_le_right _ _
  obtain ⟨S, I, x, hS0, hI0, hx0, hsol, hfeas⟩ :=
    exists_isSolution hβ hγ hμ hδ hp hq0 hq1 hν (by linarith : (0 : ℝ) ≤ S₀ - η') hη'.le
      (by linarith : S₀ - η' + η' ≤ 1) le_rfl zero_le_one (ξ := ξ) (c := c)
  refine ⟨S, I, x, I, _, hsol, ?_, ?_, by rw [hI0]; exact hη', hsol.hasDerivAt_infected, ?_⟩
  · rw [hS0, hI0, hx0]; exact ⟨by linarith, hη'.le, by linarith, le_rfl, zero_le_one⟩
  · rw [hS0, hI0, hx0]
    have : dist (S₀ - η', η', (0 : ℝ)) (S₀, (0 : ℝ), (0 : ℝ)) = η' := by
      simp [Prod.dist_eq, abs_of_pos hη', hη'.le]
    rw [this]
    exact (min_le_left _ _).trans_lt (by linarith)
  · intro t ht hdt
    obtain ⟨-, hIt0, -, -, -⟩ := hfeas t ht
    have hIt : |I t - 0| ≤ dist (S t, I t, x t) (S₀, 0, 0) := (abs_sub_le_dist _ _ _ _ _ _).2.1
    rw [sub_zero, abs_of_nonneg hIt0] at hIt
    have hgt := hball hdt
    simp only [g] at hgt
    refine ⟨?_, hIt⟩
    nlinarith [mul_nonneg hIt0 (by linarith : (0 : ℝ) ≤ transmissionFactor p (x t) * β * S t -
      (γ + μ) - G₀ / 2)]

/-! ### The no-adherence endemic equilibrium at and above the threshold -/

-- Along a solution (any real parameters), a nonnegative initial adherence share stays
-- nonnegative: `x' = k(t) x` with `k` continuous, and zero is the only solution through a zero.
private theorem IsSolution.adherence_nonneg {β γ μ δ p ξ c q ν : ℝ} {S I x : ℝ → ℝ}
    (h : IsSolution β γ μ δ p ξ c q ν S I x) (h0 : 0 ≤ x 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x t := by
  by_contra hneg
  push Not at hneg
  have hxc : ∀ r, 0 ≤ r → ContinuousAt x r := fun r hr =>
    (h.hasDerivAt_adherence r hr).continuousAt
  have hIc : ∀ r, 0 ≤ r → ContinuousAt I r := fun r hr =>
    (h.hasDerivAt_infected r hr).continuousAt
  obtain ⟨s, hs, hxs⟩ : ∃ s ∈ Icc 0 t, x s = 0 :=
    intermediate_value_Icc' ht (fun r hr => (hxc r hr.1).continuousWithinAt) ⟨hneg.le, h0⟩
  let k : ℝ → ℝ := fun r => (1 - x r) * ((1 - p) * ξ * transmissionFactor p (x r) * β * I r - c)
  have hkc : ContinuousOn k (Icc s t) := by
    intro r hr
    have h1 := hxc r (hs.1.trans hr.1)
    have h2 := hIc r (hs.1.trans hr.1)
    simp only [k, transmissionFactor]
    exact (((continuousAt_const.sub h1).mul ((((continuousAt_const.mul
      ((continuousAt_const.mul h1).add (continuousAt_const.sub h1))).mul continuousAt_const).mul
      h2).sub continuousAt_const))).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hkc
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun r y => k r * y)
    (s := fun _ => univ) (K := K.toNNReal) (f := x) (g := fun _ => (0 : ℝ))
    (fun r hr => LipschitzOnWith.of_dist_le_mul fun y _ y' _ => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hK r (Ico_subset_Icc_self hr)).trans
        (Real.le_coe_toNNReal K)) (abs_nonneg _))
    (fun r hr => (hxc r (hs.1.trans hr.1)).continuousWithinAt)
    (fun r hr => by
      have := (h.hasDerivAt_adherence r (hs.1.trans hr.1)).hasDerivWithinAt (s := Ici r)
      rw [payoff_sub] at this
      convert this using 1
      simp only [k]
      ring)
    (fun _ _ => trivial) continuousOn_const
    (fun r _ => by simpa using hasDerivWithinAt_const r (Ici r) (0 : ℝ))
    (fun _ _ => trivial) hxs
  have := heq ⟨hs.2, le_rfl⟩
  simp only at this
  linarith

-- Proof-only: the Lyapunov function of the no-adherence endemic equilibrium `(S₀, I₀, 0)`,
-- `W = (S + I - S₀ - I₀)² / 2 + γ (I - I₀)² / (2 β I₀) + γ S₀ x / (ξ β)`.
private noncomputable def lyap (β γ ξ S₀ I₀ S I x : ℝ) : ℝ :=
  (S + I - S₀ - I₀) ^ 2 / 2 + γ / (2 * β * I₀) * (I - I₀) ^ 2 + γ * S₀ / (ξ * β) * x

-- Proof-only: the derivative of `lyap` along the field of the model without vaccination.
private noncomputable def lyapDeriv (β γ μ δ p ξ c S₀ I₀ S I x : ℝ) : ℝ :=
  (S + I - S₀ - I₀) * ((μ - transmissionFactor p x * β * S * I - μ * S + δ * (1 - S - I)) +
      (transmissionFactor p x * β * S * I - (γ + μ) * I)) +
    γ / (β * I₀) * (I - I₀) * (transmissionFactor p x * β * S * I - (γ + μ) * I) +
    γ * S₀ / (ξ * β) * (x * (1 - x) * ((1 - p) * ξ * transmissionFactor p x * β * I - c))

-- Along a solution of the model without vaccination (any real parameters, any `S₀`, `I₀`),
-- `lyap` has derivative `lyapDeriv` at every `t ≥ 0`.
private theorem IsSolution.hasDerivAt_lyap {β γ μ δ p ξ c S₀ I₀ : ℝ} {S I x : ℝ → ℝ}
    (h : IsSolution β γ μ δ p ξ c 0 0 S I x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => lyap β γ ξ S₀ I₀ (S s) (I s) (x s))
      (lyapDeriv β γ μ δ p ξ c S₀ I₀ (S t) (I t) (x t)) t := by
  have hS := h.hasDerivAt_susceptible t ht
  have hI := h.hasDerivAt_infected t ht
  have hx := h.hasDerivAt_adherence t ht
  rw [payoff_sub] at hx
  have key := ((((hS.add hI).sub_const S₀).sub_const I₀).pow 2).div_const 2 |>.add
    (((hI.sub_const I₀).pow 2).const_mul (γ / (2 * β * I₀))) |>.add
    (hx.const_mul (γ * S₀ / (ξ * β)))
  unfold lyap
  convert key using 1
  simp only [lyapDeriv]
  norm_num
  ring

-- The derivative of `lyap` in closed form, for real parameters and an equilibrium `(S₀, I₀)`
-- of the model without vaccination and without adherence (`β S₀ = γ + μ`,
-- `(μ + δ) (1 - S₀ - I₀) = γ I₀`), with `β, ξ, I₀ ≠ 0`.
private theorem lyapDeriv_eq {β γ μ δ p ξ c S₀ I₀ S I x : ℝ} (hβ : β ≠ 0) (hξ : ξ ≠ 0)
    (hI₀ : I₀ ≠ 0) (hS₀ : β * S₀ = γ + μ) (hN₀ : (μ + δ) * (1 - S₀ - I₀) = γ * I₀) :
    lyapDeriv β γ μ δ p ξ c S₀ I₀ S I x =
      -(μ + δ) * (S + I - S₀ - I₀) ^ 2 - γ * (I - I₀) ^ 2 -
        γ * (1 - p) ^ 2 * S₀ * I * x ^ 2 * (1 - x) +
        γ * S₀ / (ξ * β) * ((1 - p) * ξ * β * I₀ - c) * x * (1 - x) +
        (γ / I₀ * (I - I₀) ^ 2 * (S - S₀) - γ * (1 - p) * x * (I - I₀) * (S - S₀) -
          γ * (1 - p) / I₀ * x * (I - I₀) ^ 2 * S - γ * (1 - p) * S₀ * x ^ 2 * (I - I₀)) := by
  simp only [lyapDeriv, transmissionFactor]
  linear_combination (norm := skip) (S + I - S₀ - I₀) * hN₀ +
    (γ / (β * I₀) * (I - I₀) * I) * hS₀
  field_simp
  ring

-- Bound on the derivative of `lyap` near `(S₀, I₀, 0)` on the side `x ≥ 0`: for `β, γ, ξ > 0`,
-- `0 ≤ p ≤ 1`, `0 < S₀ ≤ 1`, `I₀ > 0`, an equilibrium as in `lyapDeriv_eq`, a payoff difference
-- `(1 - p) ξ β I₀ - c ≤ 0` there, `|S - S₀|, |I - I₀| ≤ r`, `0 ≤ x ≤ r` and `r` at most
-- `1 / 2`, `I₀ / 2`, `I₀ / (6 + I₀)` and `(1 - p)² S₀ I₀ / 12`, the derivative is at most
-- `-((μ + δ) (S + I - S₀ - I₀)² + γ (I - I₀)² / 2 + γ (1 - p)² S₀ I₀ x² / 8)`.
private theorem lyapDeriv_le {β γ μ δ p ξ c S₀ I₀ S I x r : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hS₀ : 0 < S₀) (hS₁ : S₀ ≤ 1) (hI₀ : 0 < I₀)
    (hE : β * S₀ = γ + μ) (hN₀ : (μ + δ) * (1 - S₀ - I₀) = γ * I₀)
    (hD : (1 - p) * ξ * β * I₀ - c ≤ 0) (hr : r ≤ 1 / 2) (hrI : r ≤ I₀ / 2)
    (hr6 : r ≤ I₀ / (6 + I₀)) (hr12 : r ≤ (1 - p) ^ 2 * S₀ * I₀ / 12)
    (hu : |S - S₀| ≤ r) (hv : |I - I₀| ≤ r) (hx0 : 0 ≤ x) (hxr : x ≤ r) :
    lyapDeriv β γ μ δ p ξ c S₀ I₀ S I x ≤
      -((μ + δ) * (S + I - S₀ - I₀) ^ 2 + γ / 2 * (I - I₀) ^ 2 +
        γ * (1 - p) ^ 2 * S₀ * I₀ / 8 * x ^ 2) := by
  rw [lyapDeriv_eq hβ.ne' hξ.ne' hI₀.ne' hE hN₀]
  set u := S - S₀ with hudef
  set v := I - I₀ with hvdef
  set n := S + I - S₀ - I₀ with hndef
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hu
  have hq : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hκ : 0 < γ * S₀ / (ξ * β) := by positivity
  have hx1 : x ≤ 1 / 2 := hxr.trans hr
  have hIlow : I₀ / 2 ≤ I := by
    have := (abs_le.1 hv).1; linarith
  have hSabs : |S| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.1 hu).1, (abs_le.1 hu).2]
  -- the payoff term is nonpositive
  have hDterm : γ * S₀ / (ξ * β) * ((1 - p) * ξ * β * I₀ - c) * x * (1 - x) ≤ 0 := by
    have : γ * S₀ / (ξ * β) * ((1 - p) * ξ * β * I₀ - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ.le hD
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this hx0) (by linarith)
  -- the main adherence term
  have hmain : -(γ * (1 - p) ^ 2 * S₀ * I * x ^ 2 * (1 - x)) ≤
      -(γ * (1 - p) ^ 2 * S₀ * I₀ / 4 * x ^ 2) := by
    have h1 : I₀ / 2 * (1 / 2) ≤ I * (1 - x) :=
      mul_le_mul hIlow (by linarith) (by norm_num) (by linarith)
    have h2 : 0 ≤ γ * (1 - p) ^ 2 * S₀ * x ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e1 : γ * (1 - p) ^ 2 * S₀ * I * x ^ 2 * (1 - x) =
        γ * (1 - p) ^ 2 * S₀ * x ^ 2 * (I * (1 - x)) := by ring
    have e2 : γ * (1 - p) ^ 2 * S₀ * I₀ / 4 * x ^ 2 =
        γ * (1 - p) ^ 2 * S₀ * x ^ 2 * (I₀ / 2 * (1 / 2)) := by ring
    rw [e1, e2]
    linarith
  -- the cubic remainder
  have hvx : x * |v| ≤ (x ^ 2 + v ^ 2) / 2 := by
    have h1 := sq_nonneg (x - |v|)
    have h2 := sq_abs v
    linarith [show (x - |v|) ^ 2 = x ^ 2 - 2 * (x * |v|) + |v| ^ 2 by ring]
  have hT1 : γ / I₀ * v ^ 2 * u ≤ γ / I₀ * r * v ^ 2 := by
    have : γ / I₀ * v ^ 2 * u ≤ γ / I₀ * v ^ 2 * r :=
      mul_le_mul_of_nonneg_left ((le_abs_self u).trans hu) (by positivity)
    linarith
  have hT2 : -(γ * (1 - p) * x * v * u) ≤ γ * r * ((x ^ 2 + v ^ 2) / 2) := by
    have hvu : -(v * u) ≤ |v| * r := by
      have h1 := neg_abs_le (v * u)
      rw [abs_mul] at h1
      linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg v)]
    have hpx : 0 ≤ γ * x * (|v| * r) := by positivity
    calc -(γ * (1 - p) * x * v * u) = γ * (1 - p) * x * (-(v * u)) := by ring
      _ ≤ γ * (1 - p) * x * (|v| * r) := mul_le_mul_of_nonneg_left hvu (by positivity)
      _ = (1 - p) * (γ * x * (|v| * r)) := by ring
      _ ≤ 1 * (γ * x * (|v| * r)) := mul_le_mul_of_nonneg_right hq1 hpx
      _ = γ * x * (|v| * r) := one_mul _
      _ = γ * r * (x * |v|) := by ring
      _ ≤ γ * r * ((x ^ 2 + v ^ 2) / 2) := mul_le_mul_of_nonneg_left hvx (by positivity)
  have hT3 : -(γ * (1 - p) / I₀ * x * v ^ 2 * S) ≤ 2 * γ / I₀ * r * v ^ 2 := by
    have hxS : (1 - p) * (x * -S) ≤ r * 2 := by
      have h1 : x * -S ≤ x * |S| := mul_le_mul_of_nonneg_left (neg_le_abs S) hx0
      have h2 : x * |S| ≤ r * 2 := mul_le_mul hxr hSabs (abs_nonneg S) hr0
      have h3 : 0 ≤ x * |S| := mul_nonneg hx0 (abs_nonneg S)
      calc (1 - p) * (x * -S) ≤ (1 - p) * (x * |S|) := mul_le_mul_of_nonneg_left h1 hq
        _ ≤ 1 * (x * |S|) := mul_le_mul_of_nonneg_right hq1 h3
        _ ≤ r * 2 := by linarith
    have h0 : 0 ≤ γ / I₀ * v ^ 2 := by positivity
    calc -(γ * (1 - p) / I₀ * x * v ^ 2 * S) = γ / I₀ * v ^ 2 * ((1 - p) * (x * -S)) := by
          ring
      _ ≤ γ / I₀ * v ^ 2 * (r * 2) := mul_le_mul_of_nonneg_left hxS h0
      _ = 2 * γ / I₀ * r * v ^ 2 := by ring
  have hT4 : -(γ * (1 - p) * S₀ * x ^ 2 * v) ≤ γ * r * x ^ 2 := by
    have hv' : (1 - p) * S₀ * -v ≤ r := by
      have h2 : (1 - p) * S₀ ≤ 1 * 1 := mul_le_mul hq1 hS₁ hS₀.le zero_le_one
      have h3 : 0 ≤ (1 - p) * S₀ := mul_nonneg hq hS₀.le
      calc (1 - p) * S₀ * -v ≤ (1 - p) * S₀ * |v| := mul_le_mul_of_nonneg_left (neg_le_abs v) h3
        _ ≤ 1 * 1 * |v| := mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
        _ ≤ r := by linarith
    have h0 : 0 ≤ γ * x ^ 2 := by positivity
    calc -(γ * (1 - p) * S₀ * x ^ 2 * v) = γ * x ^ 2 * ((1 - p) * S₀ * -v) := by ring
      _ ≤ γ * x ^ 2 * r := mul_le_mul_of_nonneg_left hv' h0
      _ = γ * r * x ^ 2 := by ring
  -- the choice of `r`
  have hr6' : γ * r * (3 / I₀ + 1 / 2) ≤ γ / 2 := by
    have h1 : r * (6 + I₀) ≤ I₀ := by rwa [le_div_iff₀ (by linarith)] at hr6
    have h2 : r * (3 / I₀ + 1 / 2) ≤ 1 / 2 := by
      rw [show r * (3 / I₀ + 1 / 2) = r * (6 + I₀) / (2 * I₀) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_left h2 hγ.le
    linarith
  have hr12' : 3 / 2 * (γ * r) ≤ γ * (1 - p) ^ 2 * S₀ * I₀ / 8 := by
    have := mul_le_mul_of_nonneg_left hr12 hγ.le
    linarith
  have hv2 := mul_le_mul_of_nonneg_right hr6' (sq_nonneg v)
  have hx2 := mul_le_mul_of_nonneg_right hr12' (sq_nonneg x)
  have e : γ / I₀ * r * v ^ 2 + γ * r * ((x ^ 2 + v ^ 2) / 2) + 2 * γ / I₀ * r * v ^ 2 +
      γ * r * x ^ 2 = γ * r * (3 / I₀ + 1 / 2) * v ^ 2 + 3 / 2 * (γ * r) * x ^ 2 := by ring
  linarith

-- Lower bound on `lyap` (any real `S, I, x`), for `β, I₀ > 0`, `γ ≥ 0`:
-- `lyap ≥ c₀ ((S - S₀)² + (I - I₀)²) + γ S₀ x / (ξ β)` with `c₀ = min (1 / 4) (γ / (2 β I₀) / 3)`.
private theorem lyap_ge {β γ ξ S₀ I₀ S I x : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hI₀ : 0 < I₀) :
    min (1 / 4) (γ / (2 * β * I₀) / 3) * ((S - S₀) ^ 2 + (I - I₀) ^ 2) +
        γ * S₀ / (ξ * β) * x ≤ lyap β γ ξ S₀ I₀ S I x := by
  set a := γ / (2 * β * I₀)
  set c₀ := min (1 / 4) (a / 3)
  have ha : 0 ≤ a := by positivity
  have hc₀ : 0 ≤ c₀ := le_min (by norm_num) (by positivity)
  have hc₁ : c₀ ≤ 1 / 4 := min_le_left _ _
  have hc₂ : c₀ ≤ a / 3 := min_le_right _ _
  have hu : (S - S₀) ^ 2 ≤ 2 * (S + I - S₀ - I₀) ^ 2 + 2 * (I - I₀) ^ 2 := by
    nlinarith [sq_nonneg (S + I - S₀ - I₀ + (I - I₀))]
  have h1 := mul_le_mul_of_nonneg_left hu hc₀
  have h2 : 2 * c₀ * (S + I - S₀ - I₀) ^ 2 ≤ 1 / 2 * (S + I - S₀ - I₀) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : 3 * c₀ * (I - I₀) ^ 2 ≤ a * (I - I₀) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  simp only [lyap]
  nlinarith

-- On the side `x ≥ 0`, `lyap` is at least `min (c₀ ε²) (κ ε)` at sup distance `≥ ε` from
-- `(S₀, I₀, 0)` (`β, I₀ > 0`, `γ ≥ 0`, `ε > 0`, `κ = γ S₀ / (ξ β) ≥ 0`).
private theorem lyap_ge_of_le_dist {β γ ξ S₀ I₀ S I x ε : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hI₀ : 0 < I₀) (hκ : 0 ≤ γ * S₀ / (ξ * β)) (hε : 0 < ε) (hx : 0 ≤ x)
    (hd : ε ≤ dist (S, I, x) (S₀, I₀, 0)) :
    min (min (1 / 4) (γ / (2 * β * I₀) / 3) * ε ^ 2) (γ * S₀ / (ξ * β) * ε) ≤
      lyap β γ ξ S₀ I₀ S I x := by
  have hW := lyap_ge (ξ := ξ) (S₀ := S₀) (S := S) (I := I) (x := x) hβ hγ hI₀
  set c₀ := min (1 / 4) (γ / (2 * β * I₀) / 3)
  have hc₀ : 0 ≤ c₀ := le_min (by norm_num) (by positivity)
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hd
  rcases le_max_iff.1 hd with h | h
  · have : ε ^ 2 ≤ (S - S₀) ^ 2 := by
      rw [← sq_abs (S - S₀)]; exact pow_le_pow_left₀ hε.le h 2
    have := mul_le_mul_of_nonneg_left this hc₀
    have := mul_nonneg hκ hx
    nlinarith [sq_nonneg (I - I₀), min_le_left (c₀ * ε ^ 2) (γ * S₀ / (ξ * β) * ε)]
  · rcases le_max_iff.1 h with h | h
    · have : ε ^ 2 ≤ (I - I₀) ^ 2 := by
        rw [← sq_abs (I - I₀)]; exact pow_le_pow_left₀ hε.le h 2
      have := mul_le_mul_of_nonneg_left this hc₀
      have := mul_nonneg hκ hx
      nlinarith [sq_nonneg (S - S₀), min_le_left (c₀ * ε ^ 2) (γ * S₀ / (ξ * β) * ε)]
    · rw [abs_of_nonneg hx] at h
      have := mul_le_mul_of_nonneg_left h hκ
      have : 0 ≤ c₀ * ((S - S₀) ^ 2 + (I - I₀) ^ 2) := by positivity
      linarith [min_le_right (c₀ * ε ^ 2) (γ * S₀ / (ξ * β) * ε)]

-- On the side `x ≥ 0` and within sup distance `d ≤ 1` of `(S₀, I₀, 0)`, `lyap ≤ C d` with
-- `C = 2 + γ / (2 β I₀) + γ S₀ / (ξ β)` (`β, I₀ > 0`, `γ ≥ 0`, `γ S₀ / (ξ β) ≥ 0`).
private theorem lyap_le {β γ ξ S₀ I₀ S I x : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hI₀ : 0 < I₀)
    (hκ : 0 ≤ γ * S₀ / (ξ * β)) (hx : 0 ≤ x) (hd1 : dist (S, I, x) (S₀, I₀, 0) ≤ 1) :
    lyap β γ ξ S₀ I₀ S I x ≤
      (2 + γ / (2 * β * I₀) + γ * S₀ / (ξ * β)) * dist (S, I, x) (S₀, I₀, 0) := by
  set d := dist (S, I, x) (S₀, I₀, 0)
  obtain ⟨hu, hv, hxd⟩ := abs_sub_le_dist S I x S₀ I₀ 0
  rw [sub_zero, abs_of_nonneg hx] at hxd
  have ha : 0 ≤ γ / (2 * β * I₀) := by positivity
  have hd0 : 0 ≤ d := dist_nonneg
  have hn : (S + I - S₀ - I₀) ^ 2 ≤ (2 * d) ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc |S + I - S₀ - I₀| = |(S - S₀) + (I - I₀)| := by ring_nf
      _ ≤ |S - S₀| + |I - I₀| := abs_add_le _ _
      _ ≤ 2 * d := by linarith
  have hv2 : (I - I₀) ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hd2 : d ^ 2 ≤ d := by nlinarith
  simp only [lyap]
  have h1 := mul_le_mul_of_nonneg_left hv2 ha
  have h2 := mul_le_mul_of_nonneg_left hxd hκ
  have h3 := mul_le_mul_of_nonneg_left hd2 ha
  nlinarith

-- Proof-only: the hypotheses shared by the results on `(S₀, I₀, 0)` below: rates `β, γ > 0`,
-- `μ + δ > 0`, `ξ > 0`, `0 ≤ p < 1`, an equilibrium `β S₀ = γ + μ`,
-- `(μ + δ) (1 - S₀ - I₀) = γ I₀` with `0 < S₀ ≤ 1` and `I₀ > 0`, and a nonpositive payoff
-- difference `(1 - p) ξ β I₀ - c ≤ 0` there.
private structure NoAdherenceHyp (β γ μ δ p ξ c S₀ I₀ : ℝ) : Prop where
  hβ : 0 < β
  hγ : 0 < γ
  hm : 0 < μ + δ
  hξ : 0 < ξ
  hp0 : 0 ≤ p
  hp1 : p < 1
  hS₀ : 0 < S₀
  hS₁ : S₀ ≤ 1
  hI₀ : 0 < I₀
  hE : β * S₀ = γ + μ
  hN₀ : (μ + δ) * (1 - S₀ - I₀) = γ * I₀
  hD : (1 - p) * ξ * β * I₀ - c ≤ 0

-- The radius of the neighbourhood of `(S₀, I₀, 0)` on which `lyapDeriv_le` applies.
private noncomputable def trapRadius (p S₀ I₀ : ℝ) : ℝ :=
  min (1 / 2) (min (I₀ / 2) (min (I₀ / (6 + I₀)) ((1 - p) ^ 2 * S₀ * I₀ / 12)))

-- `trapRadius` is positive for `p < 1`, `S₀ > 0` and `I₀ > 0`.
private theorem trapRadius_pos {p S₀ I₀ : ℝ} (hp : p < 1) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    0 < trapRadius p S₀ I₀ := by
  have : 0 < 1 - p := by linarith
  unfold trapRadius
  refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (by positivity) (by positivity)))

-- Under `NoAdherenceHyp`, at a point within sup distance `< trapRadius` of `(S₀, I₀, 0)` with
-- `x ≥ 0`, the derivative of `lyap` is at most
-- `-((μ + δ) (S + I - S₀ - I₀)² + γ (I - I₀)² / 2 + γ (1 - p)² S₀ I₀ x² / 8)`.
private theorem lyapDeriv_le_of_dist {β γ μ δ p ξ c S₀ I₀ S I x : ℝ}
    (H : NoAdherenceHyp β γ μ δ p ξ c S₀ I₀) (hx : 0 ≤ x)
    (hd : dist (S, I, x) (S₀, I₀, 0) < trapRadius p S₀ I₀) :
    lyapDeriv β γ μ δ p ξ c S₀ I₀ S I x ≤
      -((μ + δ) * (S + I - S₀ - I₀) ^ 2 + γ / 2 * (I - I₀) ^ 2 +
        γ * (1 - p) ^ 2 * S₀ * I₀ / 8 * x ^ 2) := by
  obtain ⟨hu, hv, hxd⟩ := abs_sub_le_dist S I x S₀ I₀ 0
  rw [sub_zero, abs_of_nonneg hx] at hxd
  set r := trapRadius p S₀ I₀
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ I₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ I₀ / (6 + I₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ (1 - p) ^ 2 * S₀ * I₀ / 12 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact lyapDeriv_le H.hβ H.hγ H.hξ H.hp0 H.hp1.le H.hS₀ H.hS₁ H.hI₀ H.hE H.hN₀ H.hD hr1 hr2 hr3
    hr4 (hu.trans hd.le) (hv.trans hd.le) hx (hxd.trans hd.le)

-- Trap: under `NoAdherenceHyp`, for `0 < ε ≤ trapRadius`, a solution of the model without
-- vaccination with `x(0) ≥ 0` that starts within `ε` of `(S₀, I₀, 0)` with
-- `lyap < min (c₀ ε²) (κ ε)`, where `c₀ = min (1 / 4) (γ / (2 β I₀) / 3)` and
-- `κ = γ S₀ / (ξ β)`, stays within `ε` of `(S₀, I₀, 0)` for all `t ≥ 0`.
private theorem trap {β γ μ δ p ξ c S₀ I₀ ε : ℝ} (H : NoAdherenceHyp β γ μ δ p ξ c S₀ I₀)
    (hε : 0 < ε) (hεr : ε ≤ trapRadius p S₀ I₀) {S I x : ℝ → ℝ}
    (hsol : IsSolution β γ μ δ p ξ c 0 0 S I x) (hx0 : 0 ≤ x 0)
    (hd0 : dist (S 0, I 0, x 0) (S₀, I₀, 0) < ε)
    (hW0 : lyap β γ ξ S₀ I₀ (S 0) (I 0) (x 0) <
      min (min (1 / 4) (γ / (2 * β * I₀) / 3) * ε ^ 2) (γ * S₀ / (ξ * β) * ε)) :
    ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, I₀, 0) < ε := by
  have hκ : 0 ≤ γ * S₀ / (ξ * β) := by
    have := H.hβ; have := H.hγ; have := H.hξ; have := H.hS₀; positivity
  set f : ℝ → ℝ := fun t => dist (S t, I t, x t) (S₀, I₀, 0) with hfdef
  have hfc : ∀ t, 0 ≤ t → ContinuousAt f t := fun t ht =>
    ((hsol.hasDerivAt_susceptible t ht).continuousAt.prodMk
      ((hsol.hasDerivAt_infected t ht).continuousAt.prodMk
        (hsol.hasDerivAt_adherence t ht).continuousAt)).dist continuousAt_const
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hfar⟩ := hcon
  set K := Icc 0 t₁ ∩ f ⁻¹' Ici ε with hKdef
  have hKc : IsClosed K :=
    ContinuousOn.preimage_isClosed_of_isClosed (fun t ht => (hfc t ht.1).continuousWithinAt)
      isClosed_Icc isClosed_Ici
  have hKne : K.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hfar⟩
  have hKbdd : BddBelow K := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf K with hTdef
  have hTK : T ∈ K := hKc.csInf_mem hKne hKbdd
  have hbefore : ∀ s, 0 ≤ s → s < T → f s < ε := by
    intro s hs hsT
    by_contra hge
    push Not at hge
    have : T ≤ s := csInf_le hKbdd ⟨⟨hs, hsT.le.trans hTK.1.2⟩, hge⟩
    linarith
  have hT0 : 0 < T := by
    rcases hTK.1.1.eq_or_lt with h | h
    · have := hTK.2
      rw [← h] at this
      exact absurd hd0 (not_lt.2 this)
    · exact h
  -- `lyap` is nonincreasing on `[0, T]`
  have hanti : AntitoneOn (fun t => lyap β γ ξ S₀ I₀ (S t) (I t) (x t)) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => lyapDeriv β γ μ δ p ξ c S₀ I₀ (S t) (I t) (x t))
    · intro t ht
      exact (hsol.hasDerivAt_lyap ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hsol.hasDerivAt_lyap ht.1.le).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hle := lyapDeriv_le_of_dist H (hsol.adherence_nonneg hx0 ht.1.le)
        ((hbefore t ht.1.le ht.2).trans_le hεr)
      have h1 : 0 ≤ (μ + δ) * (S t + I t - S₀ - I₀) ^ 2 := mul_nonneg H.hm.le (sq_nonneg _)
      have h2 : 0 ≤ γ / 2 * (I t - I₀) ^ 2 := mul_nonneg (by linarith [H.hγ]) (sq_nonneg _)
      have h3 : 0 ≤ γ * (1 - p) ^ 2 * S₀ * I₀ / 8 * x t ^ 2 := by
        have := H.hγ; have := H.hS₀; have := H.hI₀; positivity
      linarith
  have hWT := hanti ⟨le_rfl, hT0.le⟩ ⟨hT0.le, le_rfl⟩ hT0.le
  have hlow := lyap_ge_of_le_dist (ξ := ξ) H.hβ H.hγ.le H.hI₀ hκ hε
    (hsol.adherence_nonneg hx0 hTK.1.1) hTK.2
  simp only at hWT
  linarith

-- Under `NoAdherenceHyp`, `(S₀, I₀, 0)` is Lyapunov stable for the solutions of the model
-- without vaccination with `x(0) ≥ 0`.
private theorem noAdherence_lyapunovStable {β γ μ δ p ξ c S₀ I₀ : ℝ}
    (H : NoAdherenceHyp β γ μ δ p ξ c S₀ I₀) :
    ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x → 0 ≤ x 0 →
      dist (S 0, I 0, x 0) (S₀, I₀, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (S₀, I₀, 0) < ε := by
  intro ε hε
  have hβ := H.hβ; have hγ := H.hγ; have hξ := H.hξ; have hS₀ := H.hS₀; have hI₀ := H.hI₀
  have hκ : 0 < γ * S₀ / (ξ * β) := by positivity
  set ε' := min ε (trapRadius p S₀ I₀) with hε'def
  have hε' : 0 < ε' := lt_min hε (trapRadius_pos H.hp1 hS₀ hI₀)
  set c₀ := min (1 / 4) (γ / (2 * β * I₀) / 3)
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  set m := min (c₀ * ε' ^ 2) (γ * S₀ / (ξ * β) * ε')
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  set C := 2 + γ / (2 * β * I₀) + γ * S₀ / (ξ * β)
  have hC : 0 < C := by positivity
  refine ⟨min ε' (min 1 (m / C)), lt_min hε' (lt_min one_pos (div_pos hm hC)),
    fun S I x hsol hx0 hd0 t ht => ?_⟩
  have hd1 : dist (S 0, I 0, x 0) (S₀, I₀, 0) < 1 :=
    hd0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdm : dist (S 0, I 0, x 0) (S₀, I₀, 0) < m / C :=
    hd0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hW0 : lyap β γ ξ S₀ I₀ (S 0) (I 0) (x 0) < m := by
    have := lyap_le (ξ := ξ) hβ hγ.le hI₀ hκ.le hx0 hd1.le
    calc lyap β γ ξ S₀ I₀ (S 0) (I 0) (x 0) ≤ C * dist (S 0, I 0, x 0) (S₀, I₀, 0) := this
      _ < C * (m / C) := mul_lt_mul_of_pos_left hdm hC
      _ = m := by field_simp
  exact (trap H hε' (min_le_right _ _) hsol hx0 (hd0.trans_le (min_le_left _ _)) hW0 t ht).trans_le
    (min_le_left _ _)

-- Arithmetic: for `1 / 2 ≤ A`, `a ≤ A`, `κ, c₂, η' > 0` and `0 < m₁ ≤ P, Q`, every real
-- `n, v, x` with `η' ≤ n² / 2 + a v² + κ x` has
-- `min (m₁ η' / (2 A)) (c₂ (η' / (2 κ))²) ≤ P n² + Q v² + c₂ x²`.
private theorem min_le_of_le_lyap {A a κ c₂ η' m₁ P Q n v x : ℝ} (hA : 1 / 2 ≤ A) (ha : a ≤ A)
    (hκ : 0 < κ) (hc₂ : 0 < c₂) (hη' : 0 < η') (hm₁ : 0 < m₁) (hP : m₁ ≤ P) (hQ : m₁ ≤ Q)
    (hW : η' ≤ n ^ 2 / 2 + a * v ^ 2 + κ * x) :
    min (m₁ * (η' / (2 * A))) (c₂ * (η' / (2 * κ)) ^ 2) ≤ P * n ^ 2 + Q * v ^ 2 + c₂ * x ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hWup : n ^ 2 / 2 + a * v ^ 2 + κ * x ≤ A * (n ^ 2 + v ^ 2) + κ * x := by
    have h1 := mul_le_mul_of_nonneg_right hA (sq_nonneg n)
    have h2 := mul_le_mul_of_nonneg_right ha (sq_nonneg v)
    linarith
  have hPn := mul_le_mul_of_nonneg_right hP (sq_nonneg n)
  have hQv := mul_le_mul_of_nonneg_right hQ (sq_nonneg v)
  have hcx : 0 ≤ c₂ * x ^ 2 := mul_nonneg hc₂.le (sq_nonneg x)
  have hPn0 : 0 ≤ m₁ * n ^ 2 := mul_nonneg hm₁.le (sq_nonneg n)
  have hQv0 : 0 ≤ m₁ * v ^ 2 := mul_nonneg hm₁.le (sq_nonneg v)
  by_cases hcase : η' / 2 ≤ A * (n ^ 2 + v ^ 2)
  · have h1 : η' / (2 * A) ≤ n ^ 2 + v ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hm₁.le
    calc min (m₁ * (η' / (2 * A))) (c₂ * (η' / (2 * κ)) ^ 2) ≤ m₁ * (η' / (2 * A)) :=
          min_le_left _ _
      _ ≤ P * n ^ 2 + Q * v ^ 2 + c₂ * x ^ 2 := by linarith
  · push Not at hcase
    have h1 : η' / (2 * κ) ≤ x := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (η' / (2 * κ)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hc₂.le
    calc min (m₁ * (η' / (2 * A))) (c₂ * (η' / (2 * κ)) ^ 2) ≤ c₂ * (η' / (2 * κ)) ^ 2 :=
          min_le_right _ _
      _ ≤ P * n ^ 2 + Q * v ^ 2 + c₂ * x ^ 2 := by nlinarith

-- If `(a - a')² + (b - b')² + (c - c')² < ε²` with `ε > 0`, the sup distance of the triples is
-- less than `ε`.
private theorem dist_lt_of_sq_sum_lt {a b c a' b' c' ε : ℝ} (hε : 0 < ε)
    (h : (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 < ε ^ 2) :
    dist (a, b, c) (a', b', c') < ε := by
  have h1 : |a - a'| < ε :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (b - b'), sq_nonneg (c - c')]) hε.le
  have h2 : |b - b'| < ε :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (a - a'), sq_nonneg (c - c')]) hε.le
  have h3 : |c - c'| < ε :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (a - a'), sq_nonneg (b - b')]) hε.le
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_lt h1 (max_lt h2 h3)

-- Under `NoAdherenceHyp`, `(S₀, I₀, 0)` attracts every solution of the model without
-- vaccination with `x(0) ≥ 0` that starts close enough to it.
private theorem noAdherence_attracting {β γ μ δ p ξ c S₀ I₀ : ℝ}
    (H : NoAdherenceHyp β γ μ δ p ξ c S₀ I₀) :
    ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x → 0 ≤ x 0 →
      dist (S 0, I 0, x 0) (S₀, I₀, 0) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (S₀, I₀, 0)) := by
  have hβ := H.hβ; have hγ := H.hγ; have hξ := H.hξ; have hS₀ := H.hS₀; have hI₀ := H.hI₀
  have hm := H.hm
  have hq : 0 < 1 - p := by linarith [H.hp1]
  obtain ⟨η, hη, hstay⟩ :=
    noAdherence_lyapunovStable H (trapRadius p S₀ I₀) (trapRadius_pos H.hp1 hS₀ hI₀)
  refine ⟨η, hη, fun S I x hsol hx0 hd0 => ?_⟩
  have hin := hstay S I x hsol hx0 hd0
  have hxt : ∀ t, 0 ≤ t → 0 ≤ x t := fun t ht => hsol.adherence_nonneg hx0 ht
  set κ := γ * S₀ / (ξ * β) with hκdef
  have hκ : 0 < κ := by positivity
  set a := γ / (2 * β * I₀) with hadef
  have ha : 0 < a := by positivity
  set c₀ := min (1 / 4) (a / 3) with hc₀def
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  set c₂ := γ * (1 - p) ^ 2 * S₀ * I₀ / 8 with hc₂def
  have hc₂ : 0 < c₂ := by positivity
  set W : ℝ → ℝ := fun t => lyap β γ ξ S₀ I₀ (S t) (I t) (x t) with hWdef
  set B : ℝ → ℝ := fun t => (μ + δ) * (S t + I t - S₀ - I₀) ^ 2 + γ / 2 * (I t - I₀) ^ 2 +
    c₂ * x t ^ 2 with hBdef
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W (lyapDeriv β γ μ δ p ξ c S₀ I₀ (S t) (I t) (x t)) t :=
    fun t ht => hsol.hasDerivAt_lyap ht
  have hdec : ∀ t, 0 ≤ t → lyapDeriv β γ μ δ p ξ c S₀ I₀ (S t) (I t) (x t) ≤ -B t :=
    fun t ht => lyapDeriv_le_of_dist H (hxt t ht) (hin t ht)
  have hB0 : ∀ t, 0 ≤ B t := fun t => by
    simp only [hBdef]; positivity
  have hxle : ∀ t, 0 ≤ t → x t ≤ 1 := fun t ht => by
    have h1 := (abs_sub_le_dist (S t) (I t) (x t) S₀ I₀ 0).2.2
    rw [sub_zero, abs_of_nonneg (hxt t ht)] at h1
    have h2 : trapRadius p S₀ I₀ ≤ 1 / 2 := min_le_left _ _
    linarith [hin t ht]
  -- `W` is nonincreasing from any time `T ≥ 0` on
  have hmono : ∀ T, 0 ≤ T → ∀ t, T ≤ t → W t ≤ W T := by
    intro T hT t hTt
    have := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => W (T + s))
      (u' := fun s => lyapDeriv β γ μ δ p ξ c S₀ I₀ (S (T + s)) (I (T + s)) (x (T + s)))
      (a := 0)
      (fun s hs => (HasDerivAt.comp_const_add T s (hWd (T + s) (by linarith))).hasDerivWithinAt)
      (fun s hs => by linarith [hdec (T + s) (by linarith), hB0 (T + s)])
      (show 0 ≤ t - T by linarith)
    simp only [neg_zero, zero_mul, exp_zero, one_mul, add_sub_cancel, add_zero] at this
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c₃ := min c₀ κ with hc₃def
  have hc₃ : 0 < c₃ := lt_min hc₀ hκ
  set η' := c₃ * ε ^ 2 with hη'def
  have hη' : 0 < η' := by positivity
  set lam := min (min (μ + δ) (γ / 2) * (η' / (2 * max (1 / 2) a)))
    (c₂ * (η' / (2 * κ)) ^ 2) with hlamdef
  have hlam : 0 < lam := by
    have : 0 < max (1 / 2 : ℝ) a := lt_max_of_lt_left (by norm_num)
    exact lt_min (mul_pos (lt_min hm (by linarith)) (by positivity)) (by positivity)
  -- while `W ≥ η'`, `B ≥ lam`
  have hBlow : ∀ t, η' ≤ W t → lam ≤ B t := fun t hWt =>
    min_le_of_le_lyap (le_max_left _ _) (le_max_right _ _) hκ hc₂ hη'
      (lt_min hm (by linarith)) (min_le_left _ _) (min_le_right _ _) hWt
  -- so `W` drops below `η'` at some time
  obtain ⟨T, hT, hWT⟩ : ∃ T, 0 ≤ T ∧ W T < η' := by
    by_contra hcon
    push Not at hcon
    have hlin : ∀ t, 0 ≤ t → W t + lam * t ≤ W 0 := by
      intro t ht
      have := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => W s + lam * s)
        (u' := fun s => lyapDeriv β γ μ δ p ξ c S₀ I₀ (S s) (I s) (x s) + lam) (a := 0)
        (fun s hs => (((hWd s hs).add ((hasDerivAt_id s).const_mul lam)).congr_deriv
          (by simp)).hasDerivWithinAt)
        (fun s hs => by linarith [hdec s hs, hBlow s (hcon s hs)]) ht
      simpa using this
    have hW0 : 0 ≤ W 0 := by
      have h1 := lyap_ge (ξ := ξ) (S₀ := S₀) (S := S 0) (I := I 0) (x := x 0) hβ hγ.le hI₀
      have h2 : 0 ≤ c₀ * ((S 0 - S₀) ^ 2 + (I 0 - I₀) ^ 2) := by positivity
      have h3 : 0 ≤ κ * x 0 := mul_nonneg hκ.le hx0
      simp only [hWdef]; linarith
    set t₀ := W 0 / lam + 1 with ht₀def
    have ht₀ : 0 ≤ t₀ := by positivity
    have h1 := hlin t₀ ht₀
    have h2 := hcon t₀ ht₀
    have h3 : lam * t₀ = W 0 + lam := by
      rw [ht₀def]; field_simp
    linarith
  refine ⟨T, fun t ht => ?_⟩
  have htT : T ≤ t := ht
  have ht0 : 0 ≤ t := hT.trans htT
  have hWt : W t < c₃ * ε ^ 2 := (hmono T hT t htT).trans_lt hWT
  have hlow := lyap_ge (ξ := ξ) (S₀ := S₀) (S := S t) (I := I t) (x := x t) hβ hγ.le hI₀
  have hx2 : κ * x t ^ 2 ≤ κ * x t := by
    have : x t ^ 2 ≤ x t := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_right (hxle t ht0) (hxt t ht0)
    exact mul_le_mul_of_nonneg_left this hκ.le
  have e1 : c₃ * ((S t - S₀) ^ 2 + (I t - I₀) ^ 2) ≤ c₀ * ((S t - S₀) ^ 2 + (I t - I₀) ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have e2 : c₃ * x t ^ 2 ≤ κ * x t ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hsum : c₃ * ((S t - S₀) ^ 2 + (I t - I₀) ^ 2 + (x t - 0) ^ 2) < c₃ * ε ^ 2 := by
    simp only [hWdef] at hWt
    rw [sub_zero]
    linarith
  exact dist_lt_of_sq_sum_lt hε (lt_of_mul_lt_mul_left hsum hc₃.le)

/-! ### Algebra of the endemic equilibria without vaccination -/

-- For `β, γ, μ, ξ, c > 0`, `δ ≥ 0` and `0 < p < 1`, write `K = (1 - p) (γ + μ) ξ / c`,
-- `m = μ + δ`, `g = γ + μ + δ`, `S₀ = (γ + μ) / β`, `Φ = K m (1 - S₀) - g S₀` and
-- `Ψ = g S₀ - K m (p - S₀)`. Then `xₘ = Φ / ((1 - p) K m)`; the payoff difference
-- `(1 - p) ξ β I₀ - c` at `(S₀, I₀, 0)`, `I₀ = m (1 - S₀) / g`, is `c Φ / (g S₀)`;
-- `1 - xₘ = Ψ / ((1 - p) K m)`; and the payoff difference `(1 - p) ξ p β I₁ - c` at
-- `(S₀ / p, I₁, 1)`, `I₁ = m (1 - S₀ / p) / g`, is `-c Ψ / (g S₀)`.
private theorem partialX_eq_and_payoff {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c) :
    let K := (1 - p) * (γ + μ) * ξ / c
    let S₀ := (γ + μ) / β
    let Φ := K * (μ + δ) * (1 - S₀) - (γ + μ + δ) * S₀
    1 / (1 - p) * (1 - (γ + μ) / (β * ((1 - p) * (γ + μ) * ξ / c *
        ((μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ))))) =
      Φ / ((1 - p) * K * (μ + δ)) ∧
    (1 - p) * ξ * β * ((μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ)))) - c =
      c * Φ / ((γ + μ + δ) * S₀) ∧
    1 - 1 / (1 - p) * (1 - (γ + μ) / (β * ((1 - p) * (γ + μ) * ξ / c *
        ((μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ))))) =
      ((γ + μ + δ) * S₀ - K * (μ + δ) * (p - S₀)) / ((1 - p) * K * (μ + δ)) ∧
    (1 - p) * ξ * p * β * ((μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ))))) - c =
      -(c * ((γ + μ + δ) * S₀ - K * (μ + δ) * (p - S₀)) / ((γ + μ + δ) * S₀)) := by
  intro K S₀ Φ
  have hq : 0 < 1 - p := by linarith
  have hm : 0 < μ + δ := by linarith
  have hg : 0 < γ + μ + δ := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [K, Φ, S₀]
    field_simp
    ring
  · simp only [K, Φ, S₀]
    field_simp
    ring
  · simp only [K, S₀]
    field_simp
    ring
  · simp only [K, S₀]
    field_simp
    ring

/-! ### The clauses of the main theorem -/

-- The disease-free equilibria of the model with vaccination (`β, γ, μ, c > 0`, `δ, p ≥ 0`,
-- `0 ≤ q ≤ 1`, `ν ≥ 0`, any real `ξ`): `(S, 0, x)` is an equilibrium iff it is `(Sf, 0, 0)` or
-- `(Sf, 0, 1)`; the first is locally asymptotically stable for all solutions if `R₀ Sf < 1` and
-- not Lyapunov stable for the feasible solutions if `R₀ Sf > 1`; the second is never Lyapunov
-- stable for them.
private theorem diseaseFree_clauses {β γ μ δ p ξ c q ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp0 : 0 ≤ p) (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hν : 0 ≤ ν) :
    (∀ S x : ℝ, IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => 0) (fun _ => x) ↔
      S = (μ * (1 - q) + δ) / (μ + ν + δ) ∧ (x = 0 ∨ x = 1)) ∧
    (β / (γ + μ) * ((μ * (1 - q) + δ) / (μ + ν + δ)) < 1 →
      (∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ (univ : Set (ℝ × ℝ × ℝ)) →
        dist (S 0, I 0, x 0) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0) < ε) ∧
      ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ (univ : Set (ℝ × ℝ × ℝ)) →
        dist (S 0, I 0, x 0) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop
          (𝓝 ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0))) ∧
    (1 < β / (γ + μ) * ((μ * (1 - q) + δ) / (μ + ν + δ)) →
      ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ {X : ℝ × ℝ × ℝ | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ X.1 + X.2.1 ≤ 1 ∧
          0 ≤ X.2.2 ∧ X.2.2 ≤ 1} →
        dist (S 0, I 0, x 0) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 0) < ε) ∧
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ {X : ℝ × ℝ × ℝ | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ X.1 + X.2.1 ≤ 1 ∧
          0 ≤ X.2.2 ∧ X.2.2 ≤ 1} →
        dist (S 0, I 0, x 0) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 1) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) ((μ * (1 - q) + δ) / (μ + ν + δ), 0, 1) < ε := by
  set Sf := (μ * (1 - q) + δ) / (μ + ν + δ) with hSfdef
  have hk : 0 < μ + ν + δ := by linarith
  have hSf0 : 0 ≤ Sf := div_nonneg (by nlinarith) hk.le
  have hSf1 : Sf ≤ 1 := by rw [div_le_one hk]; nlinarith
  have hγμ : 0 < γ + μ := by linarith
  refine ⟨fun S x => isSolution_const_diseaseFree_iff hk.ne' hc.ne', fun hR => ?_,
    fun hR => ?_, ?_⟩
  · have heq : IsSolution β γ μ δ p ξ c q ν (fun _ => Sf) (fun _ => 0) (fun _ => 0) :=
      (isSolution_const_diseaseFree_iff hk.ne' hc.ne').2 ⟨rfl, Or.inl rfl⟩
    have hJ : jacobian β γ μ δ p ξ c ν Sf 0 0 =
        !![-(μ + ν) - δ, -(β * Sf) - δ, 0; 0, β * Sf - (γ + μ), 0; 0, 0, -c] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian, transmissionFactor]
    have hneg : β * Sf - (γ + μ) < 0 := by
      have : β / (γ + μ) * Sf = β * Sf / (γ + μ) := by ring
      rw [this, div_lt_one hγμ] at hR
      linarith
    have hH : (jacobian β γ μ δ p ξ c ν Sf 0 0).IsHurwitz := by
      rw [hJ]; exact isHurwitz_diseaseFree (by linarith) hneg (by linarith)
    obtain ⟨h1, η, hη, h2⟩ := stable_of_isHurwitz (q := q) heq hH
    exact ⟨fun ε hε => (h1 ε hε).imp fun η' hη' => ⟨hη'.1, fun S I x h _ => hη'.2 S I x h⟩,
      η, hη, fun S I x h _ => h2 S I x h⟩
  · have hpos : 0 < β * Sf - (γ + μ) := by
      have : β / (γ + μ) * Sf = β * Sf / (γ + μ) := by ring
      rw [this, one_lt_div hγμ] at hR
      linarith
    have hSfpos : 0 < Sf := by
      by_contra h
      push Not at h
      have : β * Sf ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h
      linarith
    exact not_stable_of_infection_grows hβ.le hγ.le hμ.le hδ hp0 hq0 hq1 hν hSfpos hSf1 hpos
  · exact not_stable_of_adherence_falls hβ.le hγ.le hμ.le hδ hp0 hq0 hq1 hν hSf0 le_rfl
      (by linarith) (by simp; linarith)

-- The endemic equilibria with `x = 0` and `x = 1` of the model with vaccination, in terms of
-- `R₀ = β / (γ + μ)` (`β, γ, μ, p > 0`, `δ ≥ 0`, any real `ξ, c, q, ν`): for `I ≠ 0`,
-- `(S, I, 0)` is an equilibrium iff `S = 1 / R₀` and
-- `I = (μ (1 - q) + δ - (μ + ν + δ) / R₀) / (γ + μ + δ)`, and `(S, I, 1)` iff the same holds with
-- `p R₀` for `R₀`.
private theorem boundary_clauses {β γ μ δ p ξ c q ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp0 : 0 < p) :
    (∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => 0) ↔
        S = 1 / (β / (γ + μ)) ∧
          I = (μ * (1 - q) + δ - (μ + ν + δ) / (β / (γ + μ))) / (γ + μ + δ))) ∧
    (∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => 1) ↔
        S = 1 / (p * (β / (γ + μ))) ∧
          I = (μ * (1 - q) + δ - (μ + ν + δ) / (p * (β / (γ + μ)))) / (γ + μ + δ))) := by
  have hγμ : 0 < γ + μ := by linarith
  have hg : γ + μ + δ ≠ 0 := by linarith
  refine ⟨fun S I hI => ?_, fun S I hI => ?_⟩
  · rw [isSolution_const_noAdherence_iff hI hβ.ne' hg]
    have e1 : 1 / (β / (γ + μ)) = (γ + μ) / β := one_div_div _ _
    have e2 : (μ + ν + δ) / (β / (γ + μ)) = (μ + ν + δ) * ((γ + μ) / β) := by
      field_simp
    rw [e1, e2]
  · rw [isSolution_const_fullAdherence_iff hI hp0.ne' hβ.ne' hg]
    have e1 : 1 / (p * (β / (γ + μ))) = (γ + μ) / (p * β) := by field_simp
    have e2 : (μ + ν + δ) / (p * (β / (γ + μ))) = (μ + ν + δ) * ((γ + μ) / (p * β)) := by
      field_simp
    rw [e1, e2]

-- The endemic equilibria with `x = 0` and `x = 1` of the model without vaccination
-- (`β, γ, μ, p > 0`, `δ ≥ 0`, any real `ξ, c`): their formulas, and their existence in the feasible
-- region with `I > 0` exactly when `R₀ > 1`, respectively `p R₀ > 1`.
private theorem boundary_base_clauses {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp0 : 0 < p) :
    (∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 0) ↔
        S = 1 / (β / (γ + μ)) ∧ I = (μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ))))) ∧
    (∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 1) ↔
        S = 1 / (p * (β / (γ + μ))) ∧
          I = (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ)))))) ∧
    ((∃ S I : ℝ, 0 < I ∧ (S, I, (0 : ℝ)) ∈ {X : ℝ × ℝ × ℝ | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧
        X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1} ∧
        IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 0)) ↔
      1 < β / (γ + μ)) ∧
    ((∃ S I : ℝ, 0 < I ∧ (S, I, (1 : ℝ)) ∈ {X : ℝ × ℝ × ℝ | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧
        X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1} ∧
        IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 1)) ↔
      1 < p * (β / (γ + μ))) := by
  obtain ⟨h0, h1⟩ := boundary_clauses (ξ := ξ) (c := c) (q := 0) (ν := 0) hβ hγ hμ hδ hp0
  have hγμ : 0 < γ + μ := by linarith
  have hm : 0 < μ + δ := by linarith
  have hg : 0 < μ + δ + γ := by linarith
  have hθ : 0 < (μ + δ) / (μ + δ + γ) := div_pos hm hg
  have hθ1 : (μ + δ) / (μ + δ + γ) ≤ 1 := by rw [div_le_one hg]; linarith
  have e : ∀ R : ℝ, (μ * (1 - 0) + δ - (μ + 0 + δ) / R) / (γ + μ + δ) =
      (μ + δ) / (μ + δ + γ) * (1 - 1 / R) := fun R => by
    field_simp
    ring
  have hR₀ : 0 < β / (γ + μ) := div_pos hβ hγμ
  -- existence of an endemic equilibrium `(1 / R, θ (1 - 1 / R), x)` for `R > 0`
  have hex : ∀ R : ℝ, 0 < R → ∀ x : ℝ, (∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => x) ↔
        S = 1 / R ∧ I = (μ + δ) / (μ + δ + γ) * (1 - 1 / R))) → 0 ≤ x → x ≤ 1 →
      ((∃ S I : ℝ, 0 < I ∧ (S, I, x) ∈ {X : ℝ × ℝ × ℝ | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧
        X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1} ∧
        IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => x)) ↔ 1 < R) := by
    intro R hR x hiff hx0 hx1
    constructor
    · rintro ⟨S, I, hI, -, heq⟩
      obtain ⟨-, hIeq⟩ := (hiff S I hI.ne').1 heq
      have : 0 < 1 - 1 / R := by
        by_contra h
        push Not at h
        have : (μ + δ) / (μ + δ + γ) * (1 - 1 / R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le h
        linarith
      have : 1 / R < 1 := by linarith
      rwa [div_lt_one hR] at this
    · intro hR1
      have hS : 0 < 1 / R := by positivity
      have hS1 : 1 / R < 1 := by rw [div_lt_one hR]; exact hR1
      have hI : 0 < (μ + δ) / (μ + δ + γ) * (1 - 1 / R) := mul_pos hθ (by linarith)
      refine ⟨1 / R, (μ + δ) / (μ + δ + γ) * (1 - 1 / R), hI, ⟨hS.le, hI.le, ?_, hx0, hx1⟩,
        (hiff _ _ hI.ne').2 ⟨rfl, rfl⟩⟩
      have : (μ + δ) / (μ + δ + γ) * (1 - 1 / R) ≤ 1 * (1 - 1 / R) :=
        mul_le_mul_of_nonneg_right hθ1 (by linarith)
      simp only
      linarith
  have hb0 : ∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 0) ↔
        S = 1 / (β / (γ + μ)) ∧ I = (μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ)))) :=
    fun S I hI => by rw [h0 S I hI, e]
  have hb1 : ∀ S I : ℝ, I ≠ 0 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => 1) ↔
        S = 1 / (p * (β / (γ + μ))) ∧
          I = (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ))))) :=
    fun S I hI => by rw [h1 S I hI, e]
  exact ⟨hb0, hb1, hex _ hR₀ 0 hb0 le_rfl zero_le_one,
    hex _ (mul_pos hp0 hR₀) 1 hb1 zero_le_one le_rfl⟩

-- Signs at the partial-adherence equilibrium of the model without vaccination
-- (`β, γ, μ, ξ, c > 0`, `δ ≥ 0`, `0 < p < 1`), with `R₀ = β / (γ + μ)`,
-- `I₀ = (μ + δ) / (μ + δ + γ) (1 - 1 / R₀)` and `I₁ = (μ + δ) / (μ + δ + γ) (1 - 1 / (p R₀))`:
-- `xₘ > 0` iff `(1 - p) ξ β I₀ - c > 0`, `xₘ < 1` iff `(1 - p) ξ p β I₁ - c < 0`, and `xₘ > 0`
-- forces `R₀ > 1`.
private theorem partial_signs {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hδ : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c) :
    let xₘ := 1 / (1 - p) * (1 - (γ + μ) / (β * ((1 - p) * (γ + μ) * ξ / c *
        ((μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ)))))
    (0 < xₘ ↔ 0 < (1 - p) * ξ * β * ((μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ)))) - c) ∧
    (xₘ < 1 ↔
      (1 - p) * ξ * p * β * ((μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ))))) - c < 0) ∧
    (0 < xₘ → 1 < β / (γ + μ)) := by
  intro xₘ
  obtain ⟨e1, e2, e3, e4⟩ := partialX_eq_and_payoff hβ hγ hμ hδ hp0 hp1 hξ hc
  have hq : 0 < 1 - p := by linarith
  have hγμ : 0 < γ + μ := by linarith
  have hm : 0 < μ + δ := by linarith
  have hg : 0 < γ + μ + δ := by linarith
  have hK : 0 < (1 - p) * (γ + μ) * ξ / c := by positivity
  have hS₀ : 0 < (γ + μ) / β := by positivity
  have hd₁ : 0 < (1 - p) * ((1 - p) * (γ + μ) * ξ / c) * (μ + δ) := by positivity
  have hd₂ : 0 < (γ + μ + δ) * ((γ + μ) / β) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [xₘ]
    rw [e1, e2, div_pos_iff_of_pos_right hd₁, div_pos_iff_of_pos_right hd₂,
      mul_pos_iff_of_pos_left hc]
  · have h1 : xₘ < 1 ↔ 0 < 1 - xₘ := by constructor <;> intro h <;> linarith
    rw [h1]
    simp only [xₘ]
    rw [e3, e4, div_pos_iff_of_pos_right hd₁, neg_lt_zero, div_pos_iff_of_pos_right hd₂,
      mul_pos_iff_of_pos_left hc]
  · intro hx
    simp only [xₘ] at hx
    rw [e1, div_pos_iff_of_pos_right hd₁] at hx
    have h1 : 0 < 1 - (γ + μ) / β := by
      by_contra h
      push Not at h
      have : (1 - p) * (γ + μ) * ξ / c * (μ + δ) * (1 - (γ + μ) / β) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      have : 0 < (γ + μ + δ) * ((γ + μ) / β) := hd₂
      linarith
    have h2 : (γ + μ) / β < 1 := by linarith
    rw [div_lt_one hβ] at h2
    rw [one_lt_div hγμ]
    exact h2

-- The partial-adherence equilibrium of the model without vaccination (`β, γ, μ, ξ, c > 0`,
-- `δ ≥ 0`, `0 < p < 1`): its formulas, its existence in the feasible region exactly when
-- `0 < xₘ < 1`, and, when it exists, its local asymptotic stability for all solutions and the
-- instability, for the feasible solutions, of the no-adherence endemic equilibrium and, if
-- `p R₀ > 1`, of the full-adherence one.
private theorem partial_clauses {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hδ : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c) :
    let Iₘ := (μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ)
    let Sₘ := (1 - p) * (γ + μ) * ξ / c * Iₘ
    let xₘ := 1 / (1 - p) * (1 - (γ + μ) / (β * Sₘ))
    let Ω : Set (ℝ × ℝ × ℝ) :=
      {X | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1}
    (∀ S I x : ℝ, I ≠ 0 → 0 < x → x < 1 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => x) ↔
        S = Sₘ ∧ I = Iₘ ∧ x = xₘ)) ∧
    ((∃ S I x : ℝ, 0 < I ∧ 0 < x ∧ x < 1 ∧ (S, I, x) ∈ Ω ∧
        IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => x)) ↔
      0 < xₘ ∧ xₘ < 1) ∧
    (0 < xₘ → xₘ < 1 →
      ((∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
          (S 0, I 0, x 0) ∈ (univ : Set (ℝ × ℝ × ℝ)) → dist (S 0, I 0, x 0) (Sₘ, Iₘ, xₘ) < η →
          ∀ t, 0 ≤ t → dist (S t, I t, x t) (Sₘ, Iₘ, xₘ) < ε) ∧
        ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
          (S 0, I 0, x 0) ∈ (univ : Set (ℝ × ℝ × ℝ)) → dist (S 0, I 0, x 0) (Sₘ, Iₘ, xₘ) < η →
          Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (Sₘ, Iₘ, xₘ))) ∧
      (¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
          (S 0, I 0, x 0) ∈ Ω →
          dist (S 0, I 0, x 0)
            (1 / (β / (γ + μ)), (μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ))), 0) < η →
          ∀ t, 0 ≤ t → dist (S t, I t, x t)
            (1 / (β / (γ + μ)), (μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ))), 0) < ε) ∧
      (1 < p * (β / (γ + μ)) →
        ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
          (S 0, I 0, x 0) ∈ Ω →
          dist (S 0, I 0, x 0) (1 / (p * (β / (γ + μ))),
            (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ)))), 1) < η →
          ∀ t, 0 ≤ t → dist (S t, I t, x t) (1 / (p * (β / (γ + μ))),
            (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * (β / (γ + μ)))), 1) < ε)) := by
  intro Iₘ Sₘ xₘ Ω
  have hq : 0 < 1 - p := by linarith
  have hγμ : 0 < γ + μ := by linarith
  have hm : 0 < μ + δ := by linarith
  have hg : 0 < γ + μ + δ := by linarith
  have hden : 0 < (1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ := by positivity
  have hK : 0 < (1 - p) * (γ + μ) * ξ / c := by positivity
  have hI : 0 < Iₘ := div_pos hm hden
  have hS : 0 < Sₘ := mul_pos hK hI
  have hiff : ∀ S I x : ℝ, I ≠ 0 → 0 < x → x < 1 →
      (IsSolution β γ μ δ p ξ c 0 0 (fun _ => S) (fun _ => I) (fun _ => x) ↔
        S = Sₘ ∧ I = Iₘ ∧ x = xₘ) := by
    intro S I x hI0 hx0 hx1
    have h := isSolution_const_partial_iff (q := 0) (ν := 0) (S := S) hI0 hx0 hx1 hβ.ne' hc.ne'
      hξ.ne' hq.ne' hγμ.ne' (by simpa using hden.ne')
    simp only [sub_zero, mul_one, add_zero] at h
    rw [h]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [h3, h1]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [h3, h1]⟩
  obtain ⟨hs1, hs2, hs3⟩ := partial_signs hβ hγ hμ hδ hp0 hp1 hξ hc
  refine ⟨hiff, ?_, fun hx0 hx1 => ?_⟩
  · constructor
    · rintro ⟨S, I, x, hI0, hx0, hx1, -, heq⟩
      obtain ⟨-, -, rfl⟩ := (hiff S I x hI0.ne' hx0 hx1).1 heq
      exact ⟨hx0, hx1⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨Sₘ, Iₘ, xₘ, hI, hx0, hx1, ⟨hS.le, hI.le, ?_, hx0.le, hx1.le⟩,
        (hiff _ _ _ hI.ne' hx0 hx1).2 ⟨rfl, rfl, rfl⟩⟩
      change (1 - p) * (γ + μ) * ξ / c * Iₘ + Iₘ ≤ 1
      simp only [Iₘ]
      rw [← add_one_mul, mul_div_assoc', div_le_one hden]
      have : (1 - p) * (γ + μ) * ξ / c * (μ + δ) = (1 - p) * (γ + μ) * (μ + δ) * ξ / c := by ring
      nlinarith
  · -- local asymptotic stability by linearization
    have heq := (hiff Sₘ Iₘ xₘ hI.ne' hx0 hx1).2 ⟨rfl, rfl, rfl⟩
    obtain ⟨-, h2, h3⟩ := isSolution_const_iff.1 heq
    have hb : 0 < transmissionFactor p xₘ := by
      simp only [transmissionFactor]; nlinarith
    have hbS : transmissionFactor p xₘ * β * Sₘ = γ + μ := by
      have : (transmissionFactor p xₘ * β * Sₘ - (γ + μ)) * Iₘ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hI.ne'
    have hD : (1 - p) * ξ * transmissionFactor p xₘ * β * Iₘ - c = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (mul_ne_zero hx0.ne' (by linarith))
      · exact h
    have hJ : jacobian β γ μ δ p ξ c 0 Sₘ Iₘ xₘ =
        !![-(transmissionFactor p xₘ * β * Iₘ) - (μ + δ), -(γ + μ + δ), (1 - p) * β * Sₘ * Iₘ;
          transmissionFactor p xₘ * β * Iₘ, 0, -((1 - p) * β * Sₘ * Iₘ);
          0, xₘ * (1 - xₘ) * ((1 - p) * ξ * transmissionFactor p xₘ * β),
          -(xₘ * (1 - xₘ) * ((1 - p) ^ 2 * ξ * β * Iₘ))] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jacobian]
      · ring
      · linarith
      · linarith
      · simp [hD]
    have hH : (jacobian β γ μ δ p ξ c 0 Sₘ Iₘ xₘ).IsHurwitz := by
      rw [hJ]
      exact isHurwitz_partial (by positivity) hm.le hg (by positivity)
        (mul_pos (mul_pos hx0 (by linarith)) (by positivity))
        (mul_pos (mul_pos hx0 (by linarith)) (by positivity))
    obtain ⟨h1, η, hη, h2⟩ := stable_of_isHurwitz (q := 0) heq hH
    refine ⟨⟨fun ε hε => (h1 ε hε).imp fun η' hη' => ⟨hη'.1, fun S I x h _ => hη'.2 S I x h⟩,
      η, hη, fun S I x h _ => h2 S I x h⟩, ?_, fun hpR => ?_⟩
    · -- `E₀` is unstable
      have hR := hs3 hx0
      have hS₀ : 0 < 1 / (β / (γ + μ)) := by positivity
      have hS₁ : 1 / (β / (γ + μ)) < 1 := by rw [div_lt_one (by positivity)]; exact hR
      have hθ : 0 < (μ + δ) / (μ + δ + γ) := div_pos hm (by linarith)
      have hθ1 : (μ + δ) / (μ + δ + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_right hθ1 (by linarith : (0 : ℝ) ≤ 1 - 1 / (β / (γ + μ)))
      exact not_stable_of_adherence_grows hβ.le hγ.le hμ.le hδ hp0.le le_rfl zero_le_one le_rfl
        hS₀.le (mul_pos hθ (by linarith)).le (by linarith) (hs1.1 hx0)
    · -- `E₁` is unstable
      have hS₀ : 0 < 1 / (p * (β / (γ + μ))) := by positivity
      have hS₁ : 1 / (p * (β / (γ + μ))) < 1 := by rw [div_lt_one (by positivity)]; exact hpR
      have hθ : 0 < (μ + δ) / (μ + δ + γ) := div_pos hm (by linarith)
      have hθ1 : (μ + δ) / (μ + δ + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_right hθ1
        (by linarith : (0 : ℝ) ≤ 1 - 1 / (p * (β / (γ + μ))))
      exact not_stable_of_adherence_falls hβ.le hγ.le hμ.le hδ hp0.le le_rfl zero_le_one le_rfl
        hS₀.le (mul_pos hθ (by linarith)).le (by linarith) (hs2.1 hx1)

-- The threshold for the no-adherence endemic equilibrium `E₀` of the model without vaccination
-- (`β, γ, μ, ξ, c > 0`, `δ ≥ 0`, `0 < p < 1`, `R₀ > 1`): `E₀` is Lyapunov stable for the feasible
-- solutions iff `c / ξ` is at least `(R₀ - 1) (1 - p) (γ + μ) (μ + δ) / (γ + μ + δ)`, it then also
-- attracts the feasible solutions that start near it, and this condition is `xₘ ≤ 0`.
private theorem threshold_clause {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hδ : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c)
    (hR : 1 < β / (γ + μ)) :
    let Ω : Set (ℝ × ℝ × ℝ) :=
      {X | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1}
    let E₀ : ℝ × ℝ × ℝ :=
      (1 / (β / (γ + μ)), (μ + δ) / (μ + δ + γ) * (1 - 1 / (β / (γ + μ))), 0)
    let thr := (β / (γ + μ) - 1) * (1 - p) * (γ + μ) * (μ + δ) / (γ + μ + δ)
    let xₘ := 1 / (1 - p) * (1 - (γ + μ) / (β * ((1 - p) * (γ + μ) * ξ / c *
        ((μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ)))))
    ((∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
        (S 0, I 0, x 0) ∈ Ω → dist (S 0, I 0, x 0) E₀ < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) E₀ < ε) ↔ thr ≤ c / ξ) ∧
    (thr ≤ c / ξ → ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c 0 0 S I x →
        (S 0, I 0, x 0) ∈ Ω → dist (S 0, I 0, x 0) E₀ < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 E₀)) ∧
    (thr ≤ c / ξ ↔ xₘ ≤ 0) := by
  intro Ω E₀ thr xₘ
  have hγμ : 0 < γ + μ := by linarith
  have hm : 0 < μ + δ := by linarith
  have hR₀ : 0 < β / (γ + μ) := by positivity
  set S₀ := 1 / (β / (γ + μ)) with hS₀def
  set I₀ := (μ + δ) / (μ + δ + γ) * (1 - S₀) with hI₀def
  have hS₀ : 0 < S₀ := by positivity
  have hS₁ : S₀ < 1 := by rw [hS₀def, div_lt_one hR₀]; exact hR
  have hθ : 0 < (μ + δ) / (μ + δ + γ) := div_pos hm (by linarith)
  have hI₀ : 0 < I₀ := mul_pos hθ (by linarith)
  set D₀ := (1 - p) * ξ * β * I₀ - c with hD₀def
  have hthr : D₀ = ξ * thr - c := by
    simp only [hD₀def, hI₀def, hS₀def, thr]
    field_simp
    ring
  have hthr' : thr ≤ c / ξ ↔ D₀ ≤ 0 := by
    rw [le_div_iff₀ hξ, hthr]
    constructor <;> intro h <;> linarith
  obtain ⟨hs1, -, -⟩ := partial_signs hβ hγ hμ hδ hp0 hp1 hξ hc
  have hxD : xₘ ≤ 0 ↔ D₀ ≤ 0 := by
    rw [← not_lt, ← not_lt]
    exact not_congr hs1
  have hH : D₀ ≤ 0 → NoAdherenceHyp β γ μ δ p ξ c S₀ I₀ := fun hD =>
    { hβ := hβ, hγ := hγ, hm := hm, hξ := hξ, hp0 := hp0.le, hp1 := hp1, hS₀ := hS₀,
      hS₁ := hS₁.le, hI₀ := hI₀
      hE := by simp only [hS₀def]; field_simp
      hN₀ := by simp only [hI₀def]; field_simp; ring
      hD := hD }
  refine ⟨⟨fun hstab => ?_, fun hthr0 => ?_⟩, fun hthr0 => ?_, hthr'.trans hxD.symm⟩
  · by_contra hlt
    rw [hthr'] at hlt
    push Not at hlt
    have hθ1 : (μ + δ) / (μ + δ + γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_right hθ1 (by linarith : (0 : ℝ) ≤ 1 - S₀)
    exact not_stable_of_adherence_grows hβ.le hγ.le hμ.le hδ hp0.le le_rfl zero_le_one le_rfl
      hS₀.le hI₀.le (by linarith) hlt hstab
  · intro ε hε
    obtain ⟨η, hη, h⟩ := noAdherence_lyapunovStable (hH (hthr'.1 hthr0)) ε hε
    exact ⟨η, hη, fun S I x hsol hΩ hd => h S I x hsol hΩ.2.2.2.1 hd⟩
  · obtain ⟨η, hη, h⟩ := noAdherence_attracting (hH (hthr'.1 hthr0))
    exact ⟨η, hη, fun S I x hsol hΩ hd => h S I x hsol hΩ.2.2.2.1 hd⟩

-- The partial-adherence quantities of the model without vaccination depend on `c` and `ξ` only
-- through `c / ξ` (any real parameters; `ξ / c = (c / ξ)⁻¹` also with `x / 0 = 0`).
private theorem partial_ratio {β γ μ δ p : ℝ} (c' ξ' c'' ξ'' : ℝ) (h : c' / ξ' = c'' / ξ'') :
    let Iₘ (c ξ : ℝ) : ℝ := (μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ)
    let Sₘ (c ξ : ℝ) : ℝ := (1 - p) * (γ + μ) * ξ / c * Iₘ c ξ
    let xₘ (c ξ : ℝ) : ℝ := 1 / (1 - p) * (1 - (γ + μ) / (β * Sₘ c ξ))
    Sₘ c' ξ' = Sₘ c'' ξ'' ∧ Iₘ c' ξ' = Iₘ c'' ξ'' ∧ xₘ c' ξ' = xₘ c'' ξ'' := by
  intro Iₘ Sₘ xₘ
  have key : ξ' / c' = ξ'' / c'' := by rw [← inv_div, h, inv_div]
  have hI : Iₘ c' ξ' = Iₘ c'' ξ'' := by
    simp only [Iₘ, mul_div_assoc, key]
  have hS : Sₘ c' ξ' = Sₘ c'' ξ'' := by
    simp only [Sₘ, hI, mul_div_assoc, key]
  exact ⟨hS, hI, by simp only [xₘ, hS]⟩

-- The partial-adherence equilibria of the model with vaccination (`β, γ, μ, ξ, c > 0`, `δ ≥ 0`,
-- `p < 1`, `ν ≥ 0`, any real `q`): for `I ≠ 0` and `0 < x < 1`, `(S, I, x)` is an equilibrium iff
-- it is `(Sₘ, Iₘ, xₘ)` with the vaccination formulas.
private theorem partial_vaccination_clause {β γ μ δ p ξ c q ν : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c) (hν : 0 ≤ ν) :
    ∀ S I x : ℝ, I ≠ 0 → 0 < x → x < 1 →
      (IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => x) ↔
        S = (1 - p) * (γ + μ) * ξ / c *
            ((μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ)) ∧
          I = (μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ) ∧
          x = 1 / (1 - p) * (1 - (γ + μ) / (β * ((1 - p) * (γ + μ) * ξ / c *
            ((μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ)))))) := by
  intro S I x hI hx0 hx1
  have hq : 0 < 1 - p := by linarith
  have hden : 0 < (1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ := by
    have : 0 ≤ (1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c := by
      have : 0 ≤ μ + ν + δ := by linarith
      positivity
    linarith
  rw [isSolution_const_partial_iff hI hx0 hx1 hβ.ne' hc.ne' hξ.ne' hq.ne' (by linarith) hden.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3, h1]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3, h1]⟩

-- The adherence equation is the two-strategy replicator equation of the symmetric matrix game
-- whose payoff matrix at infection level `I` is
-- `[[-β I ξ, -p β I ξ], [-p β I ξ - c, -p² β I ξ - c]]` (any real parameters): pointwise,
-- `x (1 - x) (π_A - π_N) = x (π_A - π̄)` for the mean payoff `π̄`, and, at a fixed infection level,
-- `x` solves the adherence equation for `t ≥ 0` iff `(1 - x, x)` solves the replicator equation.
private theorem replicator_clauses (β ξ p c : ℝ) :
    (∀ I x : ℝ, x * (1 - x) * (payoffAdherent β ξ p c I x - payoffNonadherent β ξ p I x) =
      x * (payoffAdherent β ξ p c I x - MathlibExt.Biology.Dynamics.Replicator.meanFitness
        (fun y => !![-(β * I * ξ), -(p * β * I * ξ); -(p * β * I * ξ) - c,
          -(p ^ 2 * β * I * ξ) - c] *ᵥ y) ![1 - x, x])) ∧
    (∀ (I : ℝ) (x : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivAt x (x t * (1 - x t) *
        (payoffAdherent β ξ p c I (x t) - payoffNonadherent β ξ p I (x t))) t) ↔
      MathlibExt.Biology.Dynamics.Replicator.IsSolution
        (fun y => !![-(β * I * ξ), -(p * β * I * ξ); -(p * β * I * ξ) - c,
          -(p ^ 2 * β * I * ξ) - c] *ᵥ y) fun t => ![1 - x t, x t]) := by
  refine ⟨fun I x => ?_, fun I x => ⟨fun h => ⟨fun i t ht => ?_⟩, fun h t ht => ?_⟩⟩
  · simp [MathlibExt.Biology.Dynamics.Replicator.meanFitness, payoffAdherent, payoffNonadherent,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · fin_cases i
    · refine ((h t ht).const_sub 1).congr_deriv ?_
      simp [MathlibExt.Biology.Dynamics.Replicator.meanFitness, payoffAdherent,
        payoffNonadherent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · refine (h t ht).congr_deriv ?_
      simp [MathlibExt.Biology.Dynamics.Replicator.meanFitness, payoffAdherent,
        payoffNonadherent, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · refine (h.hasDerivAt 1 t ht).congr_deriv ?_
    simp [MathlibExt.Biology.Dynamics.Replicator.meanFitness, payoffAdherent, payoffNonadherent,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-! ### The main theorem -/

/-- **Equilibria and stability of the coupled SIRS–replicator adherence model.** Let
`β, γ, μ > 0`, `δ ≥ 0`, `0 < p < 1`, `ξ > 0`, `c > 0` and `R₀ = β / (γ + μ)`, and let `Ω` be the
feasible region `S, I ≥ 0`, `S + I ≤ 1`, `0 ≤ x ≤ 1`. An equilibrium is a state `(S, I, x)` whose
constant path solves the model (`IsSolution`). Distances are sup distances of triples. A state `E`
is Lyapunov stable for the solutions starting in a set `D` if for every `ε > 0` there is `η > 0`
such that every solution with `(S 0, I 0, x 0)` in `D` within `η` of `E` stays within `ε` of `E`
for all `t ≥ 0`; it attracts them if for some `η > 0` every such solution that starts within `η`
of `E` tends to `E`; it is locally asymptotically stable if both hold for all solutions, and
unstable if it is not Lyapunov stable for the solutions starting in `Ω`. Without vaccination
(`q = ν = 0`):

* at every state, `x (1 - x) (π_A - π_N) = x (π_A - π̄)`, where `π̄` is the mean payoff of the
  symmetric game with payoff matrix `[[-β I ξ, -p β I ξ], [-p β I ξ - c, -p² β I ξ - c]]` (rows: a
  non-adherer and an adherer, columns: their partner) at the strategy frequencies `(1 - x, x)`,
  and, for each fixed `I`, a function `x` solves `ẋ = x (1 - x) (π_A - π_N)` at every `t ≥ 0` iff
  `(1 - x, x)` solves the replicator equation of this game;
* the equilibria with `I = 0` are exactly `(1, 0, 0)` and `(1, 0, 1)`; the first is locally
  asymptotically stable if `R₀ < 1` and unstable if `R₀ > 1`, and the second is unstable;
* for `I ≠ 0`, `(S, I, 0)` is an equilibrium iff `S = 1 / R₀` and
  `I = (μ + δ) / (μ + δ + γ) (1 - 1 / R₀)`, and `(S, I, 1)` is one iff `S = 1 / (p R₀)` and
  `I = (μ + δ) / (μ + δ + γ) (1 - 1 / (p R₀))`; an equilibrium `(S, I, 0)` in `Ω` with `I > 0`
  exists iff `R₀ > 1`, and one `(S, I, 1)` iff `p R₀ > 1`;
* for `I ≠ 0` and `0 < x < 1`, `(S, I, x)` is an equilibrium iff it is `(Sₘ, Iₘ, xₘ)`, where
  `Iₘ = (μ + δ) / ((1 - p) (γ + μ) (μ + δ) ξ / c + γ + μ + δ)`, `Sₘ = (1 - p) (γ + μ) ξ / c · Iₘ`
  and `xₘ = (1 / (1 - p)) (1 - (γ + μ) / (β Sₘ))`; there is an equilibrium in `Ω` with `I > 0` and
  `0 < x < 1` iff `0 < xₘ < 1`; the formulas for `Sₘ`, `Iₘ` and `xₘ` take equal values at any two
  real pairs `(c, ξ)` with equal `c / ξ` (with `a / 0 = 0`); and if `0 < xₘ < 1`, then
  `(Sₘ, Iₘ, xₘ)` is locally asymptotically stable,
  `E₀ = (1 / R₀, (μ + δ) / (μ + δ + γ) (1 - 1 / R₀), 0)` is unstable, and, if `p R₀ > 1`, so is
  `E₁ = (1 / (p R₀), (μ + δ) / (μ + δ + γ) (1 - 1 / (p R₀)), 1)`;
* if `R₀ > 1`, then `E₀` is Lyapunov stable for the solutions starting in `Ω` iff
  `c / ξ ≥ (R₀ - 1) (1 - p) (γ + μ) (μ + δ) / (γ + μ + δ)`; in that case it also attracts them;
  and this inequality holds iff `xₘ ≤ 0`.

With vaccination, for `0 ≤ q ≤ 1` and `ν ≥ 0`, let `S⁰ = (μ (1 - q) + δ) / (μ + ν + δ)`. The
equilibria with `I = 0` are exactly `(S⁰, 0, 0)` and `(S⁰, 0, 1)`; the first is locally
asymptotically stable if `R₀ S⁰ < 1` and unstable if `R₀ S⁰ > 1`, and the second is unstable. For
`I ≠ 0`, `(S, I, 0)` is an equilibrium iff `S = 1 / R₀` and
`I = (μ (1 - q) + δ - (μ + ν + δ) / R₀) / (γ + μ + δ)`, `(S, I, 1)` is one iff the same holds with
`p R₀` in place of `R₀`, and, for `0 < x < 1`, `(S, I, x)` is one iff
`I = (μ (1 - q) + δ) / ((1 - p) (γ + μ) (μ + ν + δ) ξ / c + γ + μ + δ)`,
`S = (1 - p) (γ + μ) ξ / c · I` and `x = (1 / (1 - p)) (1 - (γ + μ) / (β S))`.

Source: C. M. Saad-Roy and A. Traulsen, "Dynamics in a behavioral–epidemiological model for
individual adherence to a nonpharmaceutical intervention", Proc. Natl. Acad. Sci. USA 120 (2023)
e2311584120, with its SI Appendix. Model Framework (eqs. 1, 2 and 3a–3c) gives the model, the
payoff matrix and the replicator equation as the rule of social learning. SI Appendix Theorem 1
lists the equilibria `(1, 0, 0)`, `(1, 0, 1)`, `E₀` (part 3a, for `R₀ > 1`), `E₁` (part 3b, for
`p R₀ > 1`) and `(Sₘ, Iₘ, xₘ)` (part 3c, eqs. 1–3 of the SI Appendix), and its proof notes that
`E₀` and `E₁` lie in the feasible region only for `R₀ > 1`, respectively `p R₀ > 1`. SI Appendix
Theorem 2 gives the local asymptotic stability of `(1, 0, 0)` for `R₀ < 1`, its instability for
`R₀ > 1` and the instability of `(1, 0, 1)` (parts 1–2), the local asymptotic stability of `E₀`
for `c / ξ` above the threshold and its instability below it (part 3a), and the local asymptotic
stability of `(Sₘ, Iₘ, xₘ)` (parts 3b–3c). Materials and Methods A (eqs. 4–6) adds that `Sₘ`,
`Iₘ` and `xₘ` depend on `c` and `ξ` only through `c / ξ`, that `(Sₘ, Iₘ, xₘ)` exists only when
`0 < xₘ < 1` and is then locally stable while `E₀` and `E₁` (if it exists) are unstable, and that
`E₁` does not exist for `p R₀ < 1`; the caption of Fig. 4 gives the value of `c / ξ` at which
`xₘ = 0`. With vaccination, Materials and Methods B (eqs. 7–13) gives the model, `S⁰`, the
reproduction number `R₀ S⁰` and the endemic equilibria, and SI Appendix Theorems 3 and 4 give the
equilibria (eqs. 17–19 of the SI Appendix) and their stability. Two parts go beyond the source: the
stability and attraction of `E₀` when `c / ξ` equals the threshold (SI Appendix Theorem 2(3a) has
strict inequalities only), and the existence of `(Sₘ, Iₘ, xₘ)` when `p R₀ = 1` (SI Appendix
Theorem 1(3c) treats `p R₀ > 1` and `p R₀ < 1`). -/
theorem coupled_sirs_replicator_npi_adherence {β γ μ δ p ξ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hp0 : 0 < p) (hp1 : p < 1) (hξ : 0 < ξ) (hc : 0 < c) :
    let R₀ := β / (γ + μ)
    let Ω : Set (ℝ × ℝ × ℝ) :=
      {X | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ X.1 + X.2.1 ≤ 1 ∧ 0 ≤ X.2.2 ∧ X.2.2 ≤ 1}
    let Equilibrium (q ν S I x : ℝ) : Prop :=
      IsSolution β γ μ δ p ξ c q ν (fun _ => S) (fun _ => I) (fun _ => x)
    let Stable (q ν : ℝ) (E : ℝ × ℝ × ℝ) (D : Set (ℝ × ℝ × ℝ)) : Prop :=
      ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ D → dist (S 0, I 0, x 0) E < η →
          ∀ t, 0 ≤ t → dist (S t, I t, x t) E < ε
    let Attracting (q ν : ℝ) (E : ℝ × ℝ × ℝ) (D : Set (ℝ × ℝ × ℝ)) : Prop :=
      ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution β γ μ δ p ξ c q ν S I x →
        (S 0, I 0, x 0) ∈ D → dist (S 0, I 0, x 0) E < η →
          Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 E)
    let Iₘ (c ξ : ℝ) : ℝ := (μ + δ) / ((1 - p) * (γ + μ) * (μ + δ) * ξ / c + γ + μ + δ)
    let Sₘ (c ξ : ℝ) : ℝ := (1 - p) * (γ + μ) * ξ / c * Iₘ c ξ
    let xₘ (c ξ : ℝ) : ℝ := 1 / (1 - p) * (1 - (γ + μ) / (β * Sₘ c ξ))
    let E₀ : ℝ × ℝ × ℝ := (1 / R₀, (μ + δ) / (μ + δ + γ) * (1 - 1 / R₀), 0)
    let E₁ : ℝ × ℝ × ℝ := (1 / (p * R₀), (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * R₀)), 1)
    let Sfree (q ν : ℝ) : ℝ := (μ * (1 - q) + δ) / (μ + ν + δ)
    let Iᵥ (q ν : ℝ) : ℝ :=
      (μ * (1 - q) + δ) / ((1 - p) * (γ + μ) * (μ + ν + δ) * ξ / c + γ + μ + δ)
    let Sᵥ (q ν : ℝ) : ℝ := (1 - p) * (γ + μ) * ξ / c * Iᵥ q ν
    -- The adherence equation is the replicator equation of the game.
    (∀ I x : ℝ, x * (1 - x) * (payoffAdherent β ξ p c I x - payoffNonadherent β ξ p I x) =
      x * (payoffAdherent β ξ p c I x - MathlibExt.Biology.Dynamics.Replicator.meanFitness
        (fun y => !![-(β * I * ξ), -(p * β * I * ξ); -(p * β * I * ξ) - c,
          -(p ^ 2 * β * I * ξ) - c] *ᵥ y) ![1 - x, x])) ∧
    (∀ (I : ℝ) (x : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivAt x (x t * (1 - x t) *
        (payoffAdherent β ξ p c I (x t) - payoffNonadherent β ξ p I (x t))) t) ↔
      MathlibExt.Biology.Dynamics.Replicator.IsSolution
        (fun y => !![-(β * I * ξ), -(p * β * I * ξ); -(p * β * I * ξ) - c,
          -(p ^ 2 * β * I * ξ) - c] *ᵥ y) fun t => ![1 - x t, x t]) ∧
    -- 1. Disease-free equilibria.
    (∀ S x : ℝ, Equilibrium 0 0 S 0 x ↔ S = 1 ∧ (x = 0 ∨ x = 1)) ∧
    (R₀ < 1 → Stable 0 0 (1, 0, 0) univ ∧ Attracting 0 0 (1, 0, 0) univ) ∧
    (1 < R₀ → ¬ Stable 0 0 (1, 0, 0) Ω) ∧
    ¬ Stable 0 0 (1, 0, 1) Ω ∧
    -- 2. Endemic equilibria with no or full adherence.
    (∀ S I : ℝ, I ≠ 0 → (Equilibrium 0 0 S I 0 ↔
      S = 1 / R₀ ∧ I = (μ + δ) / (μ + δ + γ) * (1 - 1 / R₀))) ∧
    (∀ S I : ℝ, I ≠ 0 → (Equilibrium 0 0 S I 1 ↔
      S = 1 / (p * R₀) ∧ I = (μ + δ) / (μ + δ + γ) * (1 - 1 / (p * R₀)))) ∧
    ((∃ S I : ℝ, 0 < I ∧ (S, I, (0 : ℝ)) ∈ Ω ∧ Equilibrium 0 0 S I 0) ↔ 1 < R₀) ∧
    ((∃ S I : ℝ, 0 < I ∧ (S, I, (1 : ℝ)) ∈ Ω ∧ Equilibrium 0 0 S I 1) ↔ 1 < p * R₀) ∧
    -- 3. The partial-adherence endemic equilibrium.
    (∀ S I x : ℝ, I ≠ 0 → 0 < x → x < 1 →
      (Equilibrium 0 0 S I x ↔ S = Sₘ c ξ ∧ I = Iₘ c ξ ∧ x = xₘ c ξ)) ∧
    ((∃ S I x : ℝ, 0 < I ∧ 0 < x ∧ x < 1 ∧ (S, I, x) ∈ Ω ∧ Equilibrium 0 0 S I x) ↔
      0 < xₘ c ξ ∧ xₘ c ξ < 1) ∧
    (∀ c' ξ' c'' ξ'' : ℝ, c' / ξ' = c'' / ξ'' →
      Sₘ c' ξ' = Sₘ c'' ξ'' ∧ Iₘ c' ξ' = Iₘ c'' ξ'' ∧ xₘ c' ξ' = xₘ c'' ξ'') ∧
    (0 < xₘ c ξ → xₘ c ξ < 1 →
      (Stable 0 0 (Sₘ c ξ, Iₘ c ξ, xₘ c ξ) univ ∧ Attracting 0 0 (Sₘ c ξ, Iₘ c ξ, xₘ c ξ) univ) ∧
      ¬ Stable 0 0 E₀ Ω ∧ (1 < p * R₀ → ¬ Stable 0 0 E₁ Ω)) ∧
    (1 < R₀ →
      (Stable 0 0 E₀ Ω ↔ (R₀ - 1) * (1 - p) * (γ + μ) * (μ + δ) / (γ + μ + δ) ≤ c / ξ) ∧
      ((R₀ - 1) * (1 - p) * (γ + μ) * (μ + δ) / (γ + μ + δ) ≤ c / ξ → Attracting 0 0 E₀ Ω) ∧
      ((R₀ - 1) * (1 - p) * (γ + μ) * (μ + δ) / (γ + μ + δ) ≤ c / ξ ↔ xₘ c ξ ≤ 0)) ∧
    -- With vaccination.
    ∀ q ν : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ ν →
      (∀ S x : ℝ, Equilibrium q ν S 0 x ↔ S = Sfree q ν ∧ (x = 0 ∨ x = 1)) ∧
      (R₀ * Sfree q ν < 1 →
        Stable q ν (Sfree q ν, 0, 0) univ ∧ Attracting q ν (Sfree q ν, 0, 0) univ) ∧
      (1 < R₀ * Sfree q ν → ¬ Stable q ν (Sfree q ν, 0, 0) Ω) ∧
      ¬ Stable q ν (Sfree q ν, 0, 1) Ω ∧
      (∀ S I : ℝ, I ≠ 0 → (Equilibrium q ν S I 0 ↔
        S = 1 / R₀ ∧ I = (μ * (1 - q) + δ - (μ + ν + δ) / R₀) / (γ + μ + δ))) ∧
      (∀ S I : ℝ, I ≠ 0 → (Equilibrium q ν S I 1 ↔
        S = 1 / (p * R₀) ∧ I = (μ * (1 - q) + δ - (μ + ν + δ) / (p * R₀)) / (γ + μ + δ))) ∧
      ∀ S I x : ℝ, I ≠ 0 → 0 < x → x < 1 →
        (Equilibrium q ν S I x ↔
          S = Sᵥ q ν ∧ I = Iᵥ q ν ∧ x = 1 / (1 - p) * (1 - (γ + μ) / (β * Sᵥ q ν))) := by
  intro R₀ Ω Equilibrium Stable Attracting Iₘ Sₘ xₘ E₀ E₁ Sfree Iᵥ Sᵥ
  obtain ⟨hr1, hr2⟩ := replicator_clauses β ξ p c
  have hS1 : (μ * (1 - 0) + δ) / (μ + 0 + δ) = 1 := by
    rw [div_eq_one_iff_eq (by linarith)]; ring
  obtain ⟨d1, d2, d3, d4⟩ :=
    diseaseFree_clauses (ξ := ξ) (q := 0) (ν := 0) hβ hγ hμ hδ hp0.le hc le_rfl zero_le_one le_rfl
  rw [hS1] at d1 d4
  rw [hS1, mul_one] at d2 d3
  obtain ⟨b1, b2, b3, b4⟩ := boundary_base_clauses (ξ := ξ) (c := c) hβ hγ hμ hδ hp0
  obtain ⟨p1, p2, p3⟩ := partial_clauses hβ hγ hμ hδ hp0 hp1 hξ hc
  refine ⟨hr1, hr2, d1, d2, d3, d4, b1, b2, b3, b4, p1, p2,
    fun c' ξ' c'' ξ'' h => partial_ratio c' ξ' c'' ξ'' h, p3,
    fun hR => threshold_clause hβ hγ hμ hδ hp0 hp1 hξ hc hR, fun q ν hq0 hq1 hν => ?_⟩
  obtain ⟨v1, v2, v3, v4⟩ := diseaseFree_clauses (ξ := ξ) hβ hγ hμ hδ hp0.le hc hq0 hq1 hν
  obtain ⟨w1, w2⟩ := boundary_clauses (ξ := ξ) (c := c) (q := q) (ν := ν) hβ hγ hμ hδ hp0
  exact ⟨v1, v2, v3, v4, w1, w2, partial_vaccination_clause hβ hγ hμ hδ hp1 hξ hc hν⟩

end Domains.Biology.Epidemiology.NPIAdherence
