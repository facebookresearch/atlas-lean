/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PrematureVaccineESS
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.TubeBootstrap
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Evolutionarily stable vaccination limits under dynamic vaccine availability

Singh and Kavitha (2023) extend the evolutionary vaccination game of Singh, Agarwal, Shubham and
Kavitha (`Domains.Biology.Epidemiology.PrematureVaccineESS`) by a vaccine supply whose
availability rate `ν_b + ν_e ψ` grows with the vaccinated fraction `ψ`. At each availability
epoch a susceptible agent vaccinates with the probability `q(θ, ψ)` given by the public's
response; the source uses the follow-the-crowd responses `π(β) = min {β ψ, 1}` (`fc β`). Its
ODE (2) for the infected and vaccinated fractions `θ`, `ψ` and a size variable `η` is `field`.
When `k` of the `M` influencers are vaccinated, an agent that vaccinates with probability `q` at
a limit state pays `utility`, `u = q h(θ, ψ) + i_p(θ, ψ) c_i + c_f(k)`, and a response is an
evolutionarily stable strategy against static mutations (ESSS, `IsESSS`) when its equilibrium
response is the unique static best response (`bestResponses`) at its attractor and remains so
when a small fraction of the agents vaccinates with a constant probability. The attractor and
ESSS notions are those of `PrematureVaccineESS` (`IsAttractorOf`, `IsESSASOf`), applied to this
model's field and best responses.

For rates with `λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0` and `b > d` and costs with
`c_{v_2}, c̄_{v_2} > 0`, `esss_classification` proves the source's classification of the ESSS
among the responses `π(β)`, `β ≥ 0`: the self-eradicating limit `(0, 0)` when `ρ ≤ 1` and
`h(0, 0) > 0`; for `ρ > 1`, the non-vaccinating limit `(θ*_nv, 0)` when `h_i > 0`, the
eradicating limit `(0, ψ*_e)` when `h_v < 0` and `ν_e > b ρ - ν_b / θ*_nv`, the co-occurring
limit `(θ*_o, ψ*_o)` when `h^o_v < 0` and `ν_e < b ρ - ν_b / θ*_nv`, and no ESSS otherwise when
`ν_e ≠ b ρ - ν_b / θ*_nv`; that eradicating and co-occurring ESSS never coexist, while a
non-vaccinating ESSS can coexist with either; the condition for complete eradication; and the
threshold number of vaccinated influencers of the source's Theorem 1.

## Main definitions

* `Params`, `Costs`: the rates and the costs.
* `field P q`: the ODE for a response `q`.
* `incentive P C k θ ψ`, `utility P C k q θ ψ`, `bestResponses P C k θ ψ`: the net cost of
  vaccinating, the cost of an agent and its static best responses at a limit state.
* `IsESSS P C k q x`: `q` is an ESSS at its attractor `x`.
* `CompleteEradication P C k`: every ESSS among the responses `π(β)` has `θ = 0`, and one exists.

Auxiliary notation: `rho` (`ρ`), `avail` (`ν_b + ν_e ψ`), `rate` (`ϱ`), `infectionProb`
(`i_p`), `toPrematureCosts` (the costs that `PrematureVaccineESS.sideEffectCost` reads),
`thetaNV`, `psiE`, `psiO`, `thetaO` (`θ*_nv`, `ψ*_e`, `ψ*_o`, `θ*_o`), `threshold`
(`b ρ - ν_b / θ*_nv`), `hI`, `hV`, `hVo` (`h_i`, `h_v`, `h^o_v`), `fc` (`π(β)`), `triangle`,
`etaStar` (`η*`), and the branches `psiEc`, `psiOc`, `freeState`, `endemicState` of equilibria of
constant responses.

## Main results

* `esss_classification`: for `λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d` and
  `c_{v_2}, c̄_{v_2} > 0`, the source's Lemma 3, the facts that its eradicating and co-occurring
  ESSS cannot coexist and that a non-vaccinating ESSS can coexist with either, its condition for
  complete eradication and its Theorem 1, with `h(0, 0) > 0` in the self-eradicating case.

## Implementation notes

* States are `x = (θ, ψ, η) : Fin 3 → ℝ` with the maximum norm, as in `PrematureVaccineESS`.
* Attractors are found by Lyapunov's indirect method
  (`PrematureVaccineESS.isAttractorOf_of_hasFDerivAt`); the Jacobians are block triangular
  (`Matrix.isHurwitz_of_col_two_eq_zero`). Under `λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d` and
  `ρ > 1`, the proofs that the states `(0, 0, η)` (for a response that vanishes at `ψ = 0`) and,
  when `ψ*_e < θ*_nv`, the states with `θ = 0` (for a response with values in `[0, 1]` that is
  Lipschitz on the triangle) are no attractors use solutions trapped in boxes
  (`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`).
* At `ρ = 1` the disease-free state `(0, 0, η*)` of the non-vaccinating response is not
  hyperbolic. Under `λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0` and `b > d`,
  `isAttractorOf_zero_of_rho_eq_one` shows that it is an attractor: small boxes around it trap a
  solution (`exists_forward_solution_in_Icc`), the tube bootstrap
  (`MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap`) shows that every solution starting in
  the box is that one, and in the box `ψ` decays exponentially
  (`le_exp_mul_of_hasDerivWithinAt_Ici`), `θ` decreases with `θ' ≤ -c θ²`, and `η` relaxes to
  `η*`.
* `ψ*_e` is the source's two-case formula (`psiE`); `psiE_eq` shows, for `b, ν_b > 0` and
  `ν_e ≥ 0`, that it is the value at `c = 1` of the root `psiEc c`, which is continuous in `c`.
* `c_{v_2} / 0` is read as `∞`, so the side-effect cost at `ψ = 0` is `c̄_{v_2}`, as in the
  source's Eq. (6) for `h_i`; division by zero gives `0`.

## References

* V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public",
  arXiv:2304.02380v2 (2023), Section 3 and Appendix A.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.DynamicVaccineSupplyESS

open PrematureVaccineESS (region IsAttractorOf IsESSASOf mixResponse response affineBestResponses)

/-- **Rates of the vaccination game with dynamic vaccine availability.** The infection rate `λ`
(`lam`), the recovery rate `r`, the birth rate `b`, the death rate `d`, and the basic and extra
vaccine-availability rates `ν_b` (`νb`) and `ν_e` (`νe`) of the availability rate
`ν_b + ν_e ψ`. The fields are arbitrary real numbers; each theorem states the conditions it uses.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3 (the rates and the dynamic VA rate). -/
structure Params where
  /-- infection rate `λ` -/
  lam : ℝ
  /-- recovery rate `r` -/
  r : ℝ
  /-- birth rate `b` -/
  b : ℝ
  /-- death rate `d` -/
  d : ℝ
  /-- basic vaccine-availability rate `ν_b` -/
  νb : ℝ
  /-- extra vaccine-availability rate `ν_e` -/
  νe : ℝ

/-- **Costs of the vaccination game with dynamic vaccine availability.** The fixed cost `c_{v_1}`
of the vaccine (`cv1`), the side-effect cost scale `c_{v_2}` (`cv2`) and its cap `c̄_{v_2}`
(`cvBar`), the cost `c_i` of an infection (`ci`), the cost `c_f(k)` of missing the vaccine when
`k` influencers are vaccinated (`cf`), and the number `M` of influencers. The fields are arbitrary;
each theorem states the conditions it uses.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3, "Anticipated utility". -/
structure Costs where
  /-- fixed cost `c_{v_1}` of the vaccine -/
  cv1 : ℝ
  /-- scale `c_{v_2}` of the perceived side-effect cost -/
  cv2 : ℝ
  /-- cap `c̄_{v_2}` of the perceived side-effect cost -/
  cvBar : ℝ
  /-- cost `c_i` of an infection -/
  ci : ℝ
  /-- cost `c_f(k)` of missing the vaccine when `k` influencers are vaccinated -/
  cf : ℕ → ℝ
  /-- number `M` of influencers -/
  M : ℕ

variable (P : Params) (C : Costs)

-- `ρ = λ / (r + b)`.
noncomputable def rho : ℝ := P.lam / (P.r + P.b)

-- The vaccine-availability rate `ν_b + ν_e ψ`.
def avail (ψ : ℝ) : ℝ := P.νb + P.νe * ψ

-- `ϱ(θ, ψ) = b + d + λ θ φ + (ν_b + ν_e ψ) φ + r θ`, with `φ = 1 - θ - ψ`.
def rate (θ ψ : ℝ) : ℝ :=
  P.b + P.d + P.lam * θ * (1 - θ - ψ) + avail P ψ * (1 - θ - ψ) + P.r * θ

/-- **ODE of the vaccination game with dynamic vaccine availability.** For a response
`q : ℝ → ℝ → ℝ` (in the model, the vaccination probability at the infected and vaccinated
fractions `θ` and `ψ`; the definition takes any real function) and a state `x = (θ, ψ, η)`
(`x 0, x 1, x 2`), where `η` is the size variable, `field P q x` is

  `(θ λ / (η ϱ) (1 - θ - ψ - 1 / ρ), 1 / (η ϱ) ((1 - θ - ψ) q(θ, ψ) (ν_b + ν_e ψ) - b ψ),`
  `(b - d) / ϱ - η)`,

with `ϱ = b + d + λ θ φ + (ν_b + ν_e ψ) φ + r θ`, `φ = 1 - θ - ψ` and `ρ = λ / (r + b)`;
division by zero gives `0`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3, ODE (2), there with the response
`ϖ(ψ) = min {1, β ψ}`. Standard; not stated in the cited source: the convention for division by
zero. -/
noncomputable def field (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * P.lam / (x 2 * rate P (x 0) (x 1)) * (1 - x 0 - x 1 - 1 / rho P),
    1 / (x 2 * rate P (x 0) (x 1)) *
      ((1 - x 0 - x 1) * q (x 0) (x 1) * avail P (x 1) - P.b * x 1),
    (P.b - P.d) / rate P (x 0) (x 1) - x 2]

-- The probability `i_p(θ, ψ) = λ θ / (λ θ + ν_b + ν_e ψ)` of an infection before the next
-- vaccine opportunity (division by zero gives `0`).
noncomputable def infectionProb (θ ψ : ℝ) : ℝ := P.lam * θ / (P.lam * θ + avail P ψ)

-- The costs as costs of the premature-vaccine game, whose side-effect cost
-- `min {c̄_{v_2}, c_{v_2} / ψ}` (with `c_{v_2} / 0` read as `∞`) is reused.
def toPrematureCosts : PrematureVaccineESS.Costs := ⟨C.cv1, C.cv2, C.cvBar, C.ci, 0⟩

/-- **Net cost of vaccinating in the vaccination game with dynamic vaccine availability.** When `k`
of the `M` influencers are vaccinated, the net cost of vaccinating at the infected and vaccinated
fractions `θ` and `ψ` is

  `h(θ, ψ) = c_{v_1} + (1 - k / M) min {c̄_{v_2}, c_{v_2} / ψ} - i_p(θ, ψ) c_i - c_f(k)`,

with `i_p(θ, ψ) = λ θ / (λ θ + ν_b + ν_e ψ)`, `c_{v_2} / 0` read as `∞` (so the minimum is
`c̄_{v_2}` at `ψ = 0`), and division by zero giving `0`. The definition takes any real `θ` and
`ψ` and any natural number `k`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3, Eq. (4), and Eq. (6) for the value `c̄_{v_2}` of
the minimum at `ψ = 0`. Standard; not stated in the cited source: the convention for division by
zero. -/
noncomputable def incentive (k : ℕ) (θ ψ : ℝ) : ℝ :=
  C.cv1 + (1 - (k : ℝ) / C.M) * PrematureVaccineESS.sideEffectCost (toPrematureCosts C) ψ -
    infectionProb P θ ψ * C.ci - C.cf k

/-- **Utility of an agent in the vaccination game with dynamic vaccine availability.** The cost
`u(q) = q h(θ, ψ) + i_p(θ, ψ) c_i + c_f(k)`, to be minimized, of an agent that vaccinates with
probability `q` at the infected and vaccinated fractions `θ` and `ψ` of a limit state when `k` of
the `M` influencers are vaccinated, where `h` is `incentive` and
`i_p(θ, ψ) = λ θ / (λ θ + ν_b + ν_e ψ)` (division by zero gives `0`). The definition takes any real
`q`, `θ` and `ψ`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3, Eq. (4). -/
noncomputable def utility (k : ℕ) (q θ ψ : ℝ) : ℝ :=
  q * incentive P C k θ ψ + (infectionProb P θ ψ * C.ci + C.cf k)

/-- **Static best responses in the vaccination game with dynamic vaccine availability.** At the
infected and vaccinated fractions `θ` and `ψ` of a limit state, when `k` influencers are
vaccinated, the vaccination probabilities `q ∈ [0, 1]` that minimize `utility P C k q θ ψ` over
`[0, 1]` (the definition takes any real `θ` and `ψ`).

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Definition 1 and Eq. (3) (the static best-response set). -/
noncomputable def bestResponses (k : ℕ) (θ ψ : ℝ) : Set ℝ :=
  affineBestResponses (incentive P C k θ ψ) (infectionProb P θ ψ * C.ci + C.cf k)

/-- **ESSS of the vaccination game with dynamic vaccine availability.** When `k` influencers are
vaccinated, a vaccine-response `q` is an evolutionarily stable strategy against static mutations
at the state `x = (θ, ψ, η)` when `x` is an attractor of `field P q`
(`PrematureVaccineESS.IsAttractorOf`), the equilibrium response `q* = q(θ, ψ)` is the unique
static best response at `(θ, ψ)` (`bestResponses P C k θ ψ = {q*}`), and it stays so against
every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x` as `ε → 0⁺`,
such that for all small `ε > 0` the state `y ε` is an attractor of the field of the response
`(1 - ε) q + ε p` and `{q*}` is the static best-response set at its fractions. It is
`PrematureVaccineESS.IsESSASOf (field P) (bestResponses P C k) q x`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Definition 1 (ESSS), with the combined response `ϖ_ε(q)` of
Section 3 and the attractor `Υ*_ε` of Appendix A, Lemma 7. Not stated in the cited source: the
choice of that attractor as one of a family of attractors tending to `x`. -/
def IsESSS (k : ℕ) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Prop :=
  IsESSASOf (field P) (bestResponses P C k) q x

-- `θ*_nv = 1 - 1 / ρ`.
noncomputable def thetaNV : ℝ := 1 - 1 / rho P

-- `ψ*_e`, by the source's two formulas for `ν_e > 0` and `ν_e = 0`.
noncomputable def psiE : ℝ :=
  if P.νe = 0 then P.νb / (P.b + P.νb) else
    (-(P.b + P.νb - P.νe) + Real.sqrt ((P.b + P.νb - P.νe) ^ 2 + 4 * P.νe * P.νb)) / (2 * P.νe)

-- `ψ*_o = ν_b / (b ρ - ν_e)`.
noncomputable def psiO : ℝ := P.νb / (P.b * rho P - P.νe)

-- `θ*_o = θ*_nv - ψ*_o`.
noncomputable def thetaO : ℝ := thetaNV P - psiO P

-- The threshold `b ρ - ν_b / θ*_nv` of `ν_e`.
noncomputable def threshold : ℝ := P.b * rho P - P.νb / thetaNV P

-- `h_i = h(θ*_nv, 0)`.
noncomputable def hI (k : ℕ) : ℝ := incentive P C k (thetaNV P) 0

-- `h_v = h(0, ψ*_e)`.
noncomputable def hV (k : ℕ) : ℝ := incentive P C k 0 (psiE P)

-- `h^o_v = h(θ*_o, ψ*_o)`.
noncomputable def hVo (k : ℕ) : ℝ := incentive P C k (thetaO P) (psiO P)

variable {P C}

/-! ### Equilibria of constant responses -/

-- The vaccinated fraction `ψ_e(c) = 2 c ν_b / (D + √(D² + 4 c² ν_e ν_b))`, `D = b + c ν_b - c ν_e`,
-- at the disease-free equilibrium of the constant response `c`.
noncomputable def psiEc (c : ℝ) : ℝ :=
  2 * c * P.νb / ((P.b + c * P.νb - c * P.νe) +
    Real.sqrt ((P.b + c * P.νb - c * P.νe) ^ 2 + 4 * c ^ 2 * P.νe * P.νb))

-- The vaccinated fraction `ψ_o(c) = c ν_b / (b ρ - c ν_e)` at the endemic equilibrium of the
-- constant response `c`.
noncomputable def psiOc (c : ℝ) : ℝ := c * P.νb / (P.b * rho P - c * P.νe)

-- The state `F(c) = (0, ψ_e(c), (b - d) / ϱ)`.
noncomputable def freeState (c : ℝ) : Fin 3 → ℝ :=
  ![0, psiEc (P := P) c, (P.b - P.d) / rate P 0 (psiEc (P := P) c)]

-- The state `E(c) = (θ*_nv - ψ_o(c), ψ_o(c), (b - d) / ϱ)`.
noncomputable def endemicState (c : ℝ) : Fin 3 → ℝ :=
  ![thetaNV P - psiOc (P := P) c, psiOc (P := P) c,
    (P.b - P.d) / rate P (thetaNV P - psiOc (P := P) c) (psiOc (P := P) c)]

-- For `b, ν_b > 0`, `ν_e ≥ 0` and `c ≥ 0`, the denominator of `ψ_e(c)` is positive.
theorem psiEc_den_pos (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {c : ℝ} (hc : 0 ≤ c) :
    0 < (P.b + c * P.νb - c * P.νe) +
      Real.sqrt ((P.b + c * P.νb - c * P.νe) ^ 2 + 4 * c ^ 2 * P.νe * P.νb) := by
  set D := P.b + c * P.νb - c * P.νe
  have hS : |D| ≤ Real.sqrt (D ^ 2 + 4 * c ^ 2 * P.νe * P.νb) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c, mul_nonneg hνe hνb.le])
  rcases (mul_nonneg hc hνe).eq_or_lt with h | h
  · have hD : D = P.b + c * P.νb := by simp only [D]; linarith
    have : 0 < D := by rw [hD]; nlinarith
    linarith [abs_nonneg D]
  · have hsq : D ^ 2 < D ^ 2 + 4 * c ^ 2 * P.νe * P.νb := by
      have : 0 < c := lt_of_le_of_ne hc (by rintro rfl; simp at h)
      have : 0 < 4 * c ^ 2 * P.νe * P.νb := by
        have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos this 2))
          (lt_of_le_of_ne hνe (by rintro h'; rw [← h'] at h; simp at h))) hνb
        linarith
      linarith
    have : |D| < Real.sqrt (D ^ 2 + 4 * c ^ 2 * P.νe * P.νb) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith [neg_abs_le D]

-- For `b, ν_b > 0`, `ν_e ≥ 0` and `c ≥ 0`, `ψ_e(c)` solves `(1 - ψ) c (ν_b + ν_e ψ) = b ψ` and
-- lies in `[0, 1)`.
theorem psiEc_spec (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {c : ℝ} (hc : 0 ≤ c) :
    (1 - psiEc (P := P) c) * c * avail P (psiEc (P := P) c) = P.b * psiEc (P := P) c ∧
      0 ≤ psiEc (P := P) c ∧ psiEc (P := P) c < 1 := by
  have hden := psiEc_den_pos hb hνb hνe hc
  set D := P.b + c * P.νb - c * P.νe with hD
  set S := Real.sqrt (D ^ 2 + 4 * c ^ 2 * P.νe * P.νb) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = D ^ 2 + 4 * c ^ 2 * P.νe * P.νb :=
    Real.sq_sqrt (by nlinarith [sq_nonneg c, mul_nonneg hνe hνb.le, sq_nonneg D])
  have hψ : psiEc (P := P) c = 2 * c * P.νb / (D + S) := rfl
  have hquad : c * P.νe * psiEc (P := P) c ^ 2 + D * psiEc (P := P) c - c * P.νb = 0 := by
    rw [hψ]
    field_simp
    linear_combination (-(c * P.νb)) * hS2
  refine ⟨?_, ?_, ?_⟩
  · unfold avail
    linear_combination (-1 : ℝ) * hquad
  · rw [hψ]
    exact div_nonneg (by positivity) hden.le
  · rw [hψ, div_lt_one hden]
    have : 2 * c * P.νb < D + S ∨ 2 * c * P.νb ≥ D + S := lt_or_ge _ _
    rcases this with h | h
    · exact h
    · exfalso
      -- then `ψ ≥ 1`, so `0 = (1 - ψ) c a - b ψ ≤ -b ψ < 0`
      have hge : 1 ≤ psiEc (P := P) c := by rw [hψ, le_div_iff₀ hden]; linarith
      have := hquad
      nlinarith [mul_nonneg hc hνe, mul_nonneg hc hνb.le]

/-! ### The vector field near an equilibrium -/

-- For `λ > 0`, `r, d ≥ 0` and `b > d`: `b, ρ > 0` and `(1 / ρ) λ = r + b`. The standing
-- hypotheses of the later lemmas are these together with `ν_b > 0` and `ν_e ≥ 0`.
theorem std_facts (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b) :
    0 < P.b ∧ 0 < rho P ∧ 1 / rho P * P.lam = P.r + P.b := by
  have hb : 0 < P.b := by linarith
  have hrb : 0 < P.r + P.b := by linarith
  refine ⟨hb, div_pos hlam hrb, ?_⟩
  simp only [rho]
  field_simp

-- For `λ, ν_b ≥ 0`, `ν_e ≥ 0`, `r ≥ 0` and `b + d > 0`, `ϱ > 0` (indeed `ϱ ≥ b + d`) when
-- `θ, ψ ≥ 0` and `φ = 1 - θ - ψ ≥ 0`.
theorem rate_pos (hlam : 0 ≤ P.lam) (hr : 0 ≤ P.r) (hνb : 0 ≤ P.νb) (hνe : 0 ≤ P.νe)
    (hbd : 0 < P.b + P.d) {θ ψ : ℝ} (hθ : 0 ≤ θ) (hψ : 0 ≤ ψ) (hφ : 0 ≤ 1 - θ - ψ) :
    0 < rate P θ ψ := by
  unfold rate avail
  have h1 : 0 ≤ P.lam * θ * (1 - θ - ψ) := by positivity
  have h2 : 0 ≤ (P.νb + P.νe * ψ) * (1 - θ - ψ) := by positivity
  have h3 : 0 ≤ P.r * θ := by positivity
  linarith

-- For `λ > 0`, the `θ`-component of the field is `θ (φ λ - r - b) / (η ϱ)`, `φ = 1 - θ - ψ`.
theorem field_zero (hlam : 0 < P.lam) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 0 =
      x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) / (x 2 * rate P (x 0) (x 1)) := by
  simp only [field, rho, Matrix.cons_val_zero, one_div_div]
  field_simp
  ring

-- The `ψ`- and `η`-components of the field, for any rates.
theorem field_one (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 1 =
      ((1 - x 0 - x 1) * q (x 0) (x 1) * avail P (x 1) - P.b * x 1) /
        (x 2 * rate P (x 0) (x 1)) := by
  simp only [field, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem field_two (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 2 = (P.b - P.d) / rate P (x 0) (x 1) - x 2 := by
  simp [field]

-- The coordinate projections of the state space.
private abbrev pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

-- The matrix that `hasFDerivAt_field_const` shows to be the Jacobian of the field of the
-- constant response `c` at `x`.
private noncomputable def jac (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(x 2 * rate P (x 0) (x 1))⁻¹ * ((1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam),
      (x 2 * rate P (x 0) (x 1))⁻¹ * (-(x 0 * P.lam)), 0;
    (x 2 * rate P (x 0) (x 1))⁻¹ * (-(c * avail P (x 1))),
      (x 2 * rate P (x 0) (x 1))⁻¹ * (c * ((1 - x 0 - x 1) * P.νe - avail P (x 1)) - P.b), 0;
    -(rate P (x 0) (x 1) ^ 2)⁻¹ * (P.b - P.d) *
        (P.lam * (1 - x 0 - x 1) - P.lam * x 0 - avail P (x 1) + P.r),
      -(rate P (x 0) (x 1) ^ 2)⁻¹ * (P.b - P.d) *
        (-(P.lam * x 0) + P.νe * (1 - x 0 - x 1) - avail P (x 1)), -1]

-- For `λ > 0`, the field of a constant response `c` has the Jacobian `jac c x`
-- at a state `x` with `η ≠ 0` and `ϱ ≠ 0` where the numerators of the `θ`- and `ψ`-components
-- vanish.
private theorem hasFDerivAt_field_const (hlam : 0 < P.lam) (c : ℝ)
    {x : Fin 3 → ℝ} (hη : x 2 ≠ 0) (hϱ : rate P (x 0) (x 1) ≠ 0)
    (h1 : x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) = 0)
    (h2 : (1 - x 0 - x 1) * c * avail P (x 1) - P.b * x 1 = 0) :
    HasFDerivAt (field P fun _ _ => c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac (P := P) c x))) x := by
  have hX0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have hX1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have hX2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have hφ : HasFDerivAt (fun y : Fin 3 → ℝ => 1 - y 0 - y 1) (-pr 0 - pr 1) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).sub hX0).sub hX1 using 1
    ext v
    simp
  have hA : HasFDerivAt (fun y : Fin 3 → ℝ => avail P (y 1)) (P.νe • pr 1) x :=
    (hX1.const_mul P.νe).const_add P.νb
  have hR : HasFDerivAt (fun y : Fin 3 → ℝ => rate P (y 0) (y 1))
      (P.lam • ((1 - x 0 - x 1) • pr 0 + x 0 • (-pr 0 - pr 1)) +
        (avail P (x 1) • (-pr 0 - pr 1) + (1 - x 0 - x 1) • (P.νe • pr 1)) +
        P.r • pr 0) x := by
    have := ((((hasFDerivAt_const (P.b + P.d) x).add ((hX0.const_mul P.lam).mul hφ)).add
      (hA.mul hφ)).add (hX0.const_mul P.r))
    convert this using 1
    · funext y
      simp only [rate, Pi.add_apply, Pi.mul_apply]
    · ext v
      simp
      ring
  have hne : x 2 * rate P (x 0) (x 1) ≠ 0 := mul_ne_zero hη hϱ
  have hK : HasFDerivAt (fun y : Fin 3 → ℝ => (y 2 * rate P (y 0) (y 1))⁻¹)
      (fderiv ℝ (fun y : Fin 3 → ℝ => (y 2 * rate P (y 0) (y 1))⁻¹) x) x :=
    ((hX2.differentiableAt.fun_mul hR.differentiableAt).fun_inv hne).hasFDerivAt
  have hN1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0 * ((1 - y 0 - y 1) * P.lam - P.r - P.b))
      (x 0 • (P.lam • (-pr 0 - pr 1)) + ((1 - x 0 - x 1) * P.lam - P.r - P.b) • pr 0) x :=
    hX0.fun_mul (((hφ.mul_const P.lam).sub_const P.r).sub_const P.b)
  have hN2 : HasFDerivAt (fun y : Fin 3 → ℝ => (1 - y 0 - y 1) * c * avail P (y 1) - P.b * y 1)
      ((1 - x 0 - x 1) • (c • (P.νe • pr 1)) + (c * avail P (x 1)) • (-pr 0 - pr 1) -
        P.b • pr 1) x := by
    convert ((hφ.mul_const c).mul hA).sub (hX1.const_mul P.b) using 1
    · ext v
      simp
      ring
  have hC0 := hN1.fun_mul hK
  have hC1 := hN2.fun_mul hK
  rw [h1, zero_smul, zero_add] at hC0
  rw [h2, zero_smul, zero_add] at hC1
  have hC2 := (((hasFDerivAt_inv hϱ).comp x hR).const_mul (P.b - P.d)).sub hX2
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · convert hC0 using 1
    · funext y
      rw [show (⟨0, by norm_num⟩ : Fin 3) = 0 from rfl, field_zero hlam, div_eq_mul_inv]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · convert hC1 using 1
    · funext y
      rw [show (⟨1, by norm_num⟩ : Fin 3) = 1 from rfl, field_one, div_eq_mul_inv]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · convert hC2 using 1
    · funext y
      rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, field_two, div_eq_mul_inv]
      rfl
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

-- `jac c x` is Hurwitz at a state with `η ϱ > 0`, `θ = 0`, `A = (1 - ψ) λ - r - b < 0` and
-- `c ((1 - ψ) ν_e - (ν_b + ν_e ψ)) - b < 0`.
private theorem jac_isHurwitz_free {c : ℝ} {x : Fin 3 → ℝ} (hk : 0 < x 2 * rate P (x 0) (x 1))
    (hx0 : x 0 = 0) (hA : (1 - x 0 - x 1) * P.lam - P.r - P.b < 0)
    (hB : c * ((1 - x 0 - x 1) * P.νe - avail P (x 1)) - P.b < 0) :
    (jac (P := P) c x).IsHurwitz := by
  rw [hx0] at hk hA hB
  simp only [sub_zero] at hA hB
  have hkpos : 0 < (x 2 * rate P 0 (x 1))⁻¹ := inv_pos.2 hk
  have h1 := mul_neg_of_pos_of_neg hkpos hA
  have h2 := mul_neg_of_pos_of_neg hkpos hB
  apply Matrix.isHurwitz_of_col_two_eq_zero
  · simp [jac]
  · simp [jac]
  · simp [jac]
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, hx0, zero_mul, sub_zero]
    linarith
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, hx0, zero_mul, sub_zero, neg_zero, mul_zero]
    nlinarith [mul_pos_of_neg_of_neg h1 h2]

-- For `λ > 0`, `jac c x` is Hurwitz at a state with `η ϱ > 0`, `θ > 0`, `φ λ = r + b`
-- (`φ = 1 - θ - ψ`), `c ≥ 0`, `ν_b + ν_e ψ ≥ 0` and `c φ ν_e < b`.
private theorem jac_isHurwitz_endemic (hlam : 0 < P.lam) {c : ℝ} {x : Fin 3 → ℝ}
    (hk : 0 < x 2 * rate P (x 0) (x 1)) (hx0 : 0 < x 0)
    (hA : (1 - x 0 - x 1) * P.lam - P.r - P.b = 0) (hc : 0 ≤ c) (ha : 0 ≤ avail P (x 1))
    (hB : c * (1 - x 0 - x 1) * P.νe < P.b) : (jac (P := P) c x).IsHurwitz := by
  set k := (x 2 * rate P (x 0) (x 1))⁻¹ with hkdef
  have hkpos : 0 < k := inv_pos.2 hk
  have hca : 0 ≤ c * avail P (x 1) := mul_nonneg hc ha
  have hθl : 0 < x 0 * P.lam := mul_pos hx0 hlam
  apply Matrix.isHurwitz_of_col_two_eq_zero
  · simp [jac]
  · simp [jac]
  · simp [jac]
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, ← hkdef]
    have e : (1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam = -(x 0 * P.lam) := by linarith
    rw [e]
    have : c * ((1 - x 0 - x 1) * P.νe - avail P (x 1)) - P.b < 0 := by nlinarith
    nlinarith
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, ← hkdef]
    have e : (1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam = -(x 0 * P.lam) := by linarith
    rw [e]
    have hexp : k * -(x 0 * P.lam) * (k * (c * ((1 - x 0 - x 1) * P.νe - avail P (x 1)) - P.b)) -
        k * -(x 0 * P.lam) * (k * -(c * avail P (x 1))) =
          k ^ 2 * (x 0 * P.lam) * (P.b - c * (1 - x 0 - x 1) * P.νe) := by ring
    rw [hexp]
    have : 0 < P.b - c * (1 - x 0 - x 1) * P.νe := by linarith
    positivity

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for `c ≥ 0`
-- with `(1 - ψ_e(c)) λ - r - b < 0`, `F(c)` is an attractor of every response equal to `c` near
-- it.
theorem freeState_isAttractor (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {c : ℝ} (hc : 0 ≤ c)
    (hA : (1 - psiEc (P := P) c) * P.lam - P.r - P.b < 0) {q : ℝ → ℝ → ℝ}
    (hq : ∀ᶠ y in 𝓝 (freeState (P := P) c), q (y 0) (y 1) = c) :
    IsAttractorOf (field P q) (freeState (P := P) c) := by
  obtain ⟨hb, -, -⟩ := std_facts hlam hr hd hbd
  obtain ⟨heq, hψ0, hψ1⟩ := psiEc_spec hb hνb hνe hc
  set x := freeState (P := P) c with hxdef
  set ψ := psiEc (P := P) c with hψdef
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = ψ := rfl
  have hx2 : x 2 = (P.b - P.d) / rate P (x 0) (x 1) := rfl
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hνb.le hνe (by linarith) (by rw [hx0]) (by rw [hx1]; exact hψ0)
      (by rw [hx0, hx1]; linarith)
  have hη : 0 < x 2 := by rw [hx2]; exact div_pos (by linarith) hϱ
  have h1 : x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) = 0 := by rw [hx0, zero_mul]
  have h2 : (1 - x 0 - x 1) * c * avail P (x 1) - P.b * x 1 = 0 := by
    rw [hx0, hx1, sub_zero]; linarith
  have hfeq : field P q =ᶠ[𝓝 x] field P fun _ _ => c :=
    hq.mono fun y hy => by simp only [field, hy]
  have hzero : field P (fun _ _ => c) x = 0 := by
    funext i
    match i with
    | 0 => rw [field_zero hlam, h1, zero_div]; rfl
    | 1 => rw [field_one, h2, zero_div]; rfl
    | 2 => rw [field_two, ← hx2, sub_self]; rfl
  have hB : c * ((1 - x 0 - x 1) * P.νe - avail P (x 1)) - P.b < 0 := by
    rw [hx0, hx1, sub_zero]
    rcases hc.eq_or_lt with h | h
    · rw [← h]; linarith
    · have hψpos : 0 < ψ := by
        rcases hψ0.eq_or_lt with h' | h'
        · exfalso
          rw [← h'] at heq
          unfold avail at heq
          nlinarith
        · exact h'
      have key : ψ * (c * ((1 - ψ) * P.νe - avail P ψ) - P.b) = -(c * (P.νe * ψ ^ 2 + P.νb)) := by
        unfold avail at heq ⊢
        linear_combination heq
      have : ψ * (c * ((1 - ψ) * P.νe - avail P ψ) - P.b) < 0 := by
        rw [key]
        have : 0 < c * (P.νe * ψ ^ 2 + P.νb) := mul_pos h (by positivity)
        linarith
      by_contra hge
      push Not at hge
      nlinarith [mul_nonneg hψpos.le hge]
  have hJ := (hasFDerivAt_field_const hlam c hη.ne' hϱ.ne' h1 h2).congr_of_eventuallyEq hfeq
  refine PrematureVaccineESS.isAttractorOf_of_hasFDerivAt ⟨by rw [hx0], by rw [hx1]; exact hψ0,
    by rw [hx0, hx1]; linarith, hη⟩ (hfeq.eq_of_nhds.trans hzero) hJ
    (jac_isHurwitz_free (mul_pos hη hϱ) hx0 (by rw [hx0, hx1, sub_zero]; exact hA) hB)

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for `c ≥ 0`
-- with `c ν_e < b ρ` and `θ*_nv - ψ_o(c) > 0`, `E(c)` is an attractor of every response equal to
-- `c` near it.
theorem endemicState_isAttractor (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {c : ℝ} (hc : 0 ≤ c)
    (hcν : c * P.νe < P.b * rho P) (hθ : 0 < thetaNV P - psiOc (P := P) c) {q : ℝ → ℝ → ℝ}
    (hq : ∀ᶠ y in 𝓝 (endemicState (P := P) c), q (y 0) (y 1) = c) :
    IsAttractorOf (field P q) (endemicState (P := P) c) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  set x := endemicState (P := P) c with hxdef
  have hx0 : x 0 = thetaNV P - psiOc (P := P) c := rfl
  have hx1 : x 1 = psiOc (P := P) c := rfl
  have hx2 : x 2 = (P.b - P.d) / rate P (x 0) (x 1) := rfl
  have hden : 0 < P.b * rho P - c * P.νe := by linarith
  have hψ0 : 0 ≤ psiOc (P := P) c := div_nonneg (mul_nonneg hc hνb.le) hden.le
  have hφ : 1 - x 0 - x 1 = 1 / rho P := by rw [hx0, hx1, thetaNV]; ring
  have hρinv : 0 < 1 / rho P := by positivity
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hνb.le hνe (by linarith) (by rw [hx0]; exact hθ.le) (by rw [hx1]; exact hψ0)
      (by rw [hφ]; exact hρinv.le)
  have hη : 0 < x 2 := by rw [hx2]; exact div_pos (by linarith) hϱ
  have hA : (1 - x 0 - x 1) * P.lam - P.r - P.b = 0 := by rw [hφ, hρl]; ring
  have h1 : x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) = 0 := by rw [hA, mul_zero]
  have hψeq : psiOc (P := P) c * (P.b * rho P - c * P.νe) = c * P.νb := by
    simp only [psiOc]; field_simp
  have h2 : (1 - x 0 - x 1) * c * avail P (x 1) - P.b * x 1 = 0 := by
    rw [hφ, hx1]
    unfold avail
    field_simp
    linear_combination (-1 : ℝ) * hψeq
  have hfeq : field P q =ᶠ[𝓝 x] field P fun _ _ => c :=
    hq.mono fun y hy => by simp only [field, hy]
  have hzero : field P (fun _ _ => c) x = 0 := by
    funext i
    match i with
    | 0 => rw [field_zero hlam, h1, zero_div]; rfl
    | 1 => rw [field_one, h2, zero_div]; rfl
    | 2 => rw [field_two, ← hx2, sub_self]; rfl
  have hB : c * (1 - x 0 - x 1) * P.νe < P.b := by
    rw [hφ]
    have : c * P.νe / rho P < P.b := by rw [div_lt_iff₀ hρ]; linarith
    calc c * (1 / rho P) * P.νe = c * P.νe / rho P := by ring
      _ < P.b := this
  have hJ := (hasFDerivAt_field_const hlam c hη.ne' hϱ.ne' h1 h2).congr_of_eventuallyEq hfeq
  have hθ1 : x 0 + x 1 ≤ 1 := by linarith [hφ]
  refine PrematureVaccineESS.isAttractorOf_of_hasFDerivAt ⟨by rw [hx0]; exact hθ.le,
    by rw [hx1]; exact hψ0, hθ1, hη⟩ (hfeq.eq_of_nhds.trans hzero) hJ
    (jac_isHurwitz_endemic hlam (mul_pos hη hϱ) (by rw [hx0]; exact hθ) hA hc
      (by unfold avail; rw [hx1]; positivity) hB)

/-! ### The candidate limits -/

-- For `b, ν_b > 0` and `ν_e ≥ 0`, the source's two-case `ψ*_e` is `ψ_e(1)`.
theorem psiE_eq (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) :
    psiE P = psiEc (P := P) 1 := by
  have hden := psiEc_den_pos hb hνb hνe zero_le_one
  simp only [psiE, psiEc, one_mul, one_pow, mul_one] at hden ⊢
  split_ifs with h
  · rw [h] at hden ⊢
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hden ⊢
    rw [Real.sqrt_sq (by linarith)]
    field_simp
    ring
  · have hνe' : 0 < P.νe := lt_of_le_of_ne hνe (Ne.symm h)
    set D := P.b + P.νb - P.νe
    set S := Real.sqrt (D ^ 2 + 4 * P.νe * P.νb)
    have hS2 : S ^ 2 = D ^ 2 + 4 * P.νe * P.νb := Real.sq_sqrt (by nlinarith [sq_nonneg D])
    rw [div_eq_div_iff (by positivity) hden.ne']
    linear_combination hS2

-- For `b, ν_b > 0` and `ν_e ≥ 0`, `ψ*_e > 0`, `ψ*_e < 1` and `(1 - ψ*_e)(ν_b + ν_e ψ*_e) = b ψ*_e`.
theorem psiE_spec (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) :
    (1 - psiE P) * avail P (psiE P) = P.b * psiE P ∧ 0 < psiE P ∧ psiE P < 1 := by
  obtain ⟨heq, h0, h1⟩ := psiEc_spec (P := P) hb hνb hνe zero_le_one
  rw [← psiE_eq hb hνb hνe] at heq h0 h1
  rw [mul_one] at heq
  refine ⟨heq, lt_of_le_of_ne h0 ?_, h1⟩
  intro h
  rw [← h] at heq
  unfold avail at heq
  linarith

-- For `b, ν_b > 0`, `ν_e ≥ 0` and `ψ ≥ 0`, `(1 - ψ)(ν_b + ν_e ψ) - b ψ` is positive below `ψ*_e`
-- and negative above it.
theorem sign_of_lt_psiE (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (ψ < psiE P → 0 < (1 - ψ) * avail P ψ - P.b * ψ) ∧
      (psiE P < ψ → (1 - ψ) * avail P ψ - P.b * ψ < 0) := by
  obtain ⟨heq, hpos, -⟩ := psiE_spec hb hνb hνe
  set e := psiE P
  have hL0 : P.νe - P.νb - P.b - P.νe * e < 0 := by
    have : e * (P.νe - P.νb - P.b - P.νe * e) = -P.νb := by
      unfold avail at heq; linear_combination heq
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hpos.le hge]
  have hfac : (1 - ψ) * avail P ψ - P.b * ψ =
      (ψ - e) * (-P.νe * (ψ + e) + P.νe - P.νb - P.b) := by
    unfold avail at heq ⊢
    linear_combination heq
  have hL : -P.νe * (ψ + e) + P.νe - P.νb - P.b < 0 := by nlinarith [mul_nonneg hνe hψ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hfac]; exact mul_pos_of_neg_of_neg (by linarith) hL
  · rw [hfac]; exact mul_neg_of_pos_of_neg (by linarith) hL

-- For `b, ν_b > 0`, `ν_e ≥ 0` and `ρ > 1`: `ν_e > b ρ - ν_b / θ*_nv` iff
-- `θ*_nv < ψ*_e`, and `ν_e < b ρ - ν_b / θ*_nv` iff `ψ*_e < θ*_nv`.
theorem threshold_iff (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : 1 < rho P) :
    (threshold P < P.νe ↔ thetaNV P < psiE P) ∧ (P.νe < threshold P ↔ psiE P < thetaNV P) := by
  have hρ : 0 < rho P := by linarith
  have hθ : 0 < thetaNV P := by
    simp only [thetaNV]; have : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
    linarith
  -- `g(θ*_nv) = (1 / ρ)(ν_b + ν_e θ*_nv) - b θ*_nv = (θ*_nv / ρ)(ν_e - T)`
  have hg : (1 - thetaNV P) * avail P (thetaNV P) - P.b * thetaNV P =
      thetaNV P / rho P * (P.νe - threshold P) := by
    simp only [threshold, avail, thetaNV]
    field_simp
    ring
  have hfac : 0 < thetaNV P / rho P := div_pos hθ hρ
  obtain ⟨hlt, hgt⟩ := sign_of_lt_psiE (P := P) hb hνb hνe hθ.le
  constructor
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h' | h'
      · have := hgt h'; rw [hg] at this; nlinarith
      · have : (1 - thetaNV P) * avail P (thetaNV P) - P.b * thetaNV P = 0 := by
          rw [← h']; obtain ⟨he, -, -⟩ := psiE_spec (P := P) hb hνb hνe; linarith
        rw [hg] at this
        nlinarith
    · intro h
      have := hlt h; rw [hg] at this
      by_contra hle; push Not at hle; nlinarith
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with h' | h'
      · have := hlt h'; rw [hg] at this; nlinarith
      · have : (1 - thetaNV P) * avail P (thetaNV P) - P.b * thetaNV P = 0 := by
          rw [h']; obtain ⟨he, -, -⟩ := psiE_spec (P := P) hb hνb hνe; linarith
        rw [hg] at this
        nlinarith
    · intro h
      have := hgt h; rw [hg] at this
      by_contra hle; push Not at hle; nlinarith

-- For `ν_b > 0` and `ρ > 1`: `ψ*_o > 0` and `θ*_o > 0` iff `ν_e < b ρ - ν_b / θ*_nv`.
theorem psiO_thetaO_pos_iff (hνb : 0 < P.νb) (hρ1 : 1 < rho P) :
    (0 < psiO P ∧ 0 < thetaO P) ↔ P.νe < threshold P := by
  have hρ : 0 < rho P := by linarith
  have hθ : 0 < thetaNV P := by
    simp only [thetaNV]; have : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
    linarith
  simp only [thetaO, psiO, threshold]
  constructor
  · rintro ⟨hψ, h⟩
    have hd : 0 < P.b * rho P - P.νe := by
      by_contra hle
      push Not at hle
      have : P.νb / (P.b * rho P - P.νe) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hνb.le hle
      linarith
    have h1 : P.νb < thetaNV P * (P.b * rho P - P.νe) := by
      rw [← div_lt_iff₀ hd]; linarith
    have h2 : P.νb / thetaNV P < P.b * rho P - P.νe := by
      rw [div_lt_iff₀ hθ]; linarith
    linarith
  · intro h
    have h3 : P.νb / thetaNV P < P.b * rho P - P.νe := by linarith
    have hd : 0 < P.b * rho P - P.νe := lt_trans (div_pos hνb hθ) h3
    have h4 : P.νb < (P.b * rho P - P.νe) * thetaNV P := (div_lt_iff₀ hθ).1 h3
    refine ⟨div_pos hνb hd, ?_⟩
    have : P.νb / (P.b * rho P - P.νe) < thetaNV P := by
      rw [div_lt_iff₀ hd]; linarith
    linarith

-- `E(1)` has the fractions `(θ*_o, ψ*_o)`.
theorem endemicState_one : endemicState (P := P) 1 0 = thetaO P ∧
    endemicState (P := P) 1 1 = psiO P := by
  simp [endemicState, thetaO, psiO, psiOc]

/-! ### Equilibria -/

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), a zero `x` of
-- the field of a response `q` in the state region has `θ = 0` or `φ λ = r + b`,
-- `φ q (ν_b + ν_e ψ) = b ψ` and `η = (b - d) / ϱ`.
theorem field_eq_zero_cases (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {q : ℝ → ℝ → ℝ} {x : Fin 3 → ℝ} (hx : x ∈ region)
    (h0 : field P q x = 0) :
    (x 0 = 0 ∨ (1 - x 0 - x 1) * P.lam - P.r - P.b = 0) ∧
      (1 - x 0 - x 1) * q (x 0) (x 1) * avail P (x 1) - P.b * x 1 = 0 ∧
      x 2 = (P.b - P.d) / rate P (x 0) (x 1) := by
  obtain ⟨hx0, hx1, hx01, hx2⟩ := hx
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hνb.le hνe (by linarith) hx0 hx1 (by linarith)
  have hk : x 2 * rate P (x 0) (x 1) ≠ 0 := (mul_pos hx2 hϱ).ne'
  have c0 := congrFun h0 0
  have c1 := congrFun h0 1
  have c2 := congrFun h0 2
  rw [field_zero hlam, Pi.zero_apply, div_eq_zero_iff, or_iff_left hk] at c0
  rw [field_one, Pi.zero_apply, div_eq_zero_iff, or_iff_left hk] at c1
  rw [field_two, Pi.zero_apply, sub_eq_zero] at c2
  exact ⟨mul_eq_zero.1 c0, c1, c2.symm⟩

/-! ### States that are not attractors -/

-- The field of the constant response `0` is `C¹` at every state with `η ≠ 0` and `ϱ ≠ 0`.
private theorem contDiffAt_field_zero {y : Fin 3 → ℝ} (hη : y 2 ≠ 0)
    (hϱ : rate P (y 0) (y 1) ≠ 0) : ContDiffAt ℝ 1 (field P fun _ _ => 0) y := by
  have hR : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => rate P (z 0) (z 1)) y := by
    unfold rate avail
    fun_prop
  have hk : y 2 * rate P (y 0) (y 1) ≠ 0 := mul_ne_zero hη hϱ
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => z 0 * P.lam / (z 2 * rate P (z 0) (z 1)) *
      (1 - z 0 - z 1 - 1 / rho P)) y
    exact ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 0 y).mul contDiffAt_const |>.div
      ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y).mul hR) hk).mul (by fun_prop)
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => 1 / (z 2 * rate P (z 0) (z 1)) *
      ((1 - z 0 - z 1) * (fun _ _ => (0 : ℝ)) (z 0) (z 1) * avail P (z 1) - P.b * z 1)) y
    exact (contDiffAt_const.div ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y).mul hR) hk).mul
      (by unfold avail; fun_prop)
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => (P.b - P.d) / rate P (z 0) (z 1) - z 2) y
    exact (contDiffAt_const.div hR hϱ).sub (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y)

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ > 1`, no
-- state `(0, 0, η)` is an attractor of a response that vanishes at `ψ = 0`: forward solutions
-- trapped in the boxes `[θ₁, 1 - 1 / ρ] × {0} × [η₁, η₂]`, which start as close to it as wanted,
-- keep `θ ≥ θ₁` (`exists_forward_solution_in_Icc`).
private theorem not_isAttractor_origin (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : 1 < rho P) {q : ℝ → ℝ → ℝ}
    (hq : ∀ θ, q θ 0 = 0) {x : Fin 3 → ℝ} (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ¬ IsAttractorOf (field P q) x := by
  rintro ⟨hreg, h0, -, δ, hδ, hatt⟩
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hbd' : 0 < P.b - P.d := by linarith
  have hbdpos : 0 < P.b + P.d := by linarith
  obtain ⟨-, -, h3⟩ := field_eq_zero_cases hlam hr hd hbd hνb hνe hreg h0
  rw [hx0, hx1] at h3
  -- the box
  set θ₂ := 1 - 1 / rho P with hθ₂
  have hρinv : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
  have hρinv0 : 0 < 1 / rho P := by positivity
  have hθ₂pos : 0 < θ₂ := by linarith
  set θ₁ := min (δ / 2) (θ₂ / 2) with hθ₁
  have hθ₁pos : 0 < θ₁ := lt_min (by linarith) (by linarith)
  have hθ₁δ : θ₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hθ₁θ₂ : θ₁ ≤ θ₂ := (min_le_right _ _).trans (by linarith)
  set R := P.b + P.d + P.lam + P.νb + P.r with hR
  have hRge : P.b + P.d ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  set η₁ := (P.b - P.d) / R with hη₁
  set η₂ := (P.b - P.d) / (P.b + P.d) with hη₂
  have hη₁pos : 0 < η₁ := div_pos hbd' hRpos
  have hη₁₂ : η₁ ≤ η₂ := div_le_div_of_nonneg_left hbd'.le hbdpos hRge
  have hrate : ∀ θ, 0 ≤ θ → θ ≤ 1 → P.b + P.d ≤ rate P θ 0 ∧ rate P θ 0 ≤ R := by
    intro θ h0θ h1θ
    simp only [rate, avail, mul_zero, add_zero, sub_zero, hR]
    have h4 : 0 ≤ θ * (1 - θ) := mul_nonneg h0θ (by linarith)
    have h5 : θ * (1 - θ) ≤ 1 := by nlinarith
    have e1 : P.lam * θ * (1 - θ) ≤ P.lam := by
      have := mul_le_mul_of_nonneg_left h5 hlam.le
      nlinarith
    have e2 : P.νb * (1 - θ) ≤ P.νb := by nlinarith
    have e3 : P.r * θ ≤ P.r := by nlinarith
    constructor <;> nlinarith [mul_nonneg hlam.le h4, mul_nonneg hνb.le (sub_nonneg.2 h1θ),
      mul_nonneg hr h0θ]
  have hx2 : x 2 = (P.b - P.d) / rate P 0 0 := h3
  have hr00 := hrate 0 le_rfl zero_le_one
  have hx2lo : η₁ ≤ x 2 := by
    rw [hx2]
    exact div_le_div_of_nonneg_left hbd'.le (by linarith) hr00.2
  have hx2hi : x 2 ≤ η₂ := by
    rw [hx2]
    exact div_le_div_of_nonneg_left hbd'.le hbdpos hr00.1
  let lo : Fin 3 → ℝ := ![θ₁, 0, η₁]
  let hi : Fin 3 → ℝ := ![θ₂, 0, η₂]
  have hlohi : lo ≤ hi := by
    intro i
    fin_cases i
    · exact hθ₁θ₂
    · exact le_rfl
    · exact hη₁₂
  -- on the box `ψ = 0`, `θ ∈ [θ₁, θ₂]` and `η ∈ [η₁, η₂]`
  have hbox : ∀ y ∈ Icc lo hi, y 1 = 0 ∧ θ₁ ≤ y 0 ∧ y 0 ≤ θ₂ ∧ η₁ ≤ y 2 ∧ y 2 ≤ η₂ := by
    intro y hy
    exact ⟨le_antisymm (hy.2 1) (hy.1 1), hy.1 0, hy.2 0, hy.1 2, hy.2 2⟩
  have hϱbox : ∀ y ∈ Icc lo hi, P.b + P.d ≤ rate P (y 0) (y 1) ∧ rate P (y 0) (y 1) ≤ R := by
    intro y hy
    obtain ⟨hy1, hy0, hy0', -, -⟩ := hbox y hy
    rw [hy1]
    exact hrate (y 0) (by linarith) (by linarith)
  -- the field of `q` equals that of the constant response `0` on the box
  have hEq : EqOn (field P fun _ _ => 0) (field P q) (Icc lo hi) := by
    intro y hy
    have hy1 := (hbox y hy).1
    simp only [field, hy1, hq]
  have hcd : ContDiffOn ℝ 1 (field P fun _ _ => 0) (Icc lo hi) := by
    intro y hy
    obtain ⟨-, -, -, hy2, -⟩ := hbox y hy
    exact (contDiffAt_field_zero (by linarith) (by linarith [(hϱbox y hy).1])).contDiffWithinAt
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero (convex_Icc lo hi) isCompact_Icc
  have hKq : LipschitzOnWith K (field P q) (Icc lo hi) := by
    intro a ha c hc
    rw [← hEq ha, ← hEq hc]
    exact hK ha hc
  -- the field points into the box on its faces
  have hin : ∀ y ∈ Icc lo hi, ∀ i,
      (y i = lo i → 0 ≤ field P q y i) ∧ (y i = hi i → field P q y i ≤ 0) := by
    intro y hy i
    obtain ⟨hy1, hy0, hy0', hy2, -⟩ := hbox y hy
    have hϱ := hϱbox y hy
    have hk : 0 < y 2 * rate P (y 0) (y 1) := mul_pos (by linarith) (by linarith)
    have hk0 : 0 < y 2 * rate P (y 0) 0 := hy1 ▸ hk
    fin_cases i
    · rw [show (⟨0, by norm_num⟩ : Fin 3) = 0 from rfl, field_zero hlam, hy1]
      refine ⟨fun h => div_nonneg (mul_nonneg (by linarith) ?_) hk0.le, fun h => ?_⟩
      · have : 1 / rho P ≤ 1 - y 0 := by
          have : y 0 = θ₁ := h
          linarith
        have h' : 1 / rho P * P.lam ≤ (1 - y 0) * P.lam := mul_le_mul_of_nonneg_right this hlam.le
        linarith
      · have hy0e : y 0 = θ₂ := h
        have : (1 - y 0 - 0) * P.lam - P.r - P.b = 0 := by rw [hy0e, hθ₂]; linarith
        rw [this, mul_zero, zero_div]
    · rw [show (⟨1, by norm_num⟩ : Fin 3) = 1 from rfl, field_one, hy1, hq]
      simp
    · rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, field_two]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hy2e : y 2 = η₁ := h
        rw [hy2e, sub_nonneg]
        exact div_le_div_of_nonneg_left hbd'.le (by linarith) hϱ.2
      · have hy2e : y 2 = η₂ := h
        rw [hy2e, sub_nonpos]
        exact div_le_div_of_nonneg_left hbd'.le hbdpos hϱ.1
  -- the trapped solution from `(θ₁, 0, η)`
  let x₀ : Fin 3 → ℝ := ![θ₁, 0, x 2]
  have hx₀ : x₀ ∈ Icc lo hi := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hx2lo
    · exact hθ₁θ₂
    · exact le_rfl
    · exact hx2hi
  obtain ⟨γ, hγ0, hγbox, hγ⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hlohi hKq hin 0 hx₀
  have hγsol : ∀ t, 0 ≤ t → HasDerivAt γ (field P q (γ t)) t := fun t ht => hγ t ht
  have hγreg : γ 0 ∈ region := by
    rw [hγ0]
    exact ⟨hθ₁pos.le, le_rfl, by simp only [x₀]; norm_num; linarith, by
      simp only [x₀]; norm_num; linarith⟩
  have hγdist : dist (γ 0) x < δ := by
    rw [hγ0, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simp [x₀, hx0, abs_of_pos hθ₁pos, hθ₁δ]
    · simp [x₀, hx1, hδ]
    · simp [x₀, hδ]
  have hlim := tendsto_pi_nhds.1 (hatt γ hγsol hγreg hγdist) 0
  rw [hx0] at hlim
  have hge : θ₁ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => (hbox _ (hγbox t ht)).2.1)
  linarith


-- The triangle `θ, ψ ≥ 0`, `θ + ψ ≤ 1` of infected and vaccinated fractions.
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

-- The field of the constant response `c`, as a function of the state and of `c`, is `C¹` at
-- every point with `η ≠ 0` and `ϱ ≠ 0`.
private theorem contDiffAt_field_param {z : (Fin 3 → ℝ) × ℝ} (hη : z.1 2 ≠ 0)
    (hϱ : rate P (z.1 0) (z.1 1) ≠ 0) :
    ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => field P (fun _ _ => w.2) w.1) z := by
  have hR : ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => rate P (w.1 0) (w.1 1)) z := by
    unfold rate avail
    fun_prop
  have h2 : ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => w.1 2) z := by fun_prop
  have hk : z.1 2 * rate P (z.1 0) (z.1 1) ≠ 0 := mul_ne_zero hη hϱ
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => w.1 0 * P.lam /
      (w.1 2 * rate P (w.1 0) (w.1 1)) * (1 - w.1 0 - w.1 1 - 1 / rho P)) z
    exact ((by fun_prop : ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => w.1 0 * P.lam) z).div
      (h2.mul hR) hk).mul (by fun_prop)
  · change ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ => 1 / (w.1 2 * rate P (w.1 0) (w.1 1)) *
      ((1 - w.1 0 - w.1 1) * w.2 * avail P (w.1 1) - P.b * w.1 1)) z
    exact (contDiffAt_const.div (h2.mul hR) hk).mul (by unfold avail; fun_prop)
  · change ContDiffAt ℝ 1 (fun w : (Fin 3 → ℝ) × ℝ =>
      (P.b - P.d) / rate P (w.1 0) (w.1 1) - w.1 2) z
    exact (contDiffAt_const.div hR hϱ).sub h2

-- For `λ, ν_b, ν_e, r ≥ 0`, on the triangle `b + d ≤ ϱ ≤ b + d + λ + (ν_b + ν_e) + r`.
private theorem rate_bounds (hlam : 0 ≤ P.lam) (hr : 0 ≤ P.r) (hνb : 0 ≤ P.νb) (hνe : 0 ≤ P.νe)
    {θ ψ : ℝ} (hθ : 0 ≤ θ) (hψ : 0 ≤ ψ) (hθψ : θ + ψ ≤ 1) :
    P.b + P.d ≤ rate P θ ψ ∧ rate P θ ψ ≤ P.b + P.d + P.lam + (P.νb + P.νe) + P.r := by
  have hφ : 0 ≤ 1 - θ - ψ := by linarith
  have hφ1 : 1 - θ - ψ ≤ 1 := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hψ1 : ψ ≤ 1 := by linarith
  have ha0 : 0 ≤ P.νb + P.νe * ψ := by positivity
  have e1 : P.lam * θ * (1 - θ - ψ) ≤ P.lam := by
    have h1 : θ * (1 - θ - ψ) ≤ 1 := by
      calc θ * (1 - θ - ψ) ≤ 1 * 1 := mul_le_mul hθ1 hφ1 hφ zero_le_one
        _ = 1 := one_mul 1
    calc P.lam * θ * (1 - θ - ψ) = P.lam * (θ * (1 - θ - ψ)) := by ring
      _ ≤ P.lam * 1 := mul_le_mul_of_nonneg_left h1 hlam
      _ = P.lam := mul_one _
  have e2 : (P.νb + P.νe * ψ) * (1 - θ - ψ) ≤ P.νb + P.νe := by
    have h1 : P.νb + P.νe * ψ ≤ P.νb + P.νe := by
      have := mul_le_mul_of_nonneg_left hψ1 hνe; linarith
    calc (P.νb + P.νe * ψ) * (1 - θ - ψ) ≤ (P.νb + P.νe * ψ) * 1 :=
          mul_le_mul_of_nonneg_left hφ1 ha0
      _ ≤ P.νb + P.νe := by rw [mul_one]; exact h1
  have e3 : P.r * θ ≤ P.r := by
    have := mul_le_mul_of_nonneg_left hθ1 hr; linarith
  have f1 : 0 ≤ P.lam * θ * (1 - θ - ψ) := mul_nonneg (mul_nonneg hlam hθ) hφ
  have f2 : 0 ≤ (P.νb + P.νe * ψ) * (1 - θ - ψ) := mul_nonneg ha0 hφ
  have f3 : 0 ≤ P.r * θ := mul_nonneg hr hθ
  unfold rate avail
  constructor <;> linarith

-- The retraction `(θ, ψ, η) ↦ (θ, min {ψ, 1 - θ}, η)`, which is `1`-Lipschitz.
private def retract (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![y 0, min (y 1) (1 - y 0), y 2]

private theorem lipschitzWith_retract : LipschitzWith 1 retract := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  fin_cases i
  · exact dist_le_pi_dist y z 0
  · simp only [retract, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa [Real.dist_eq] using dist_le_pi_dist y z 1
    · have := dist_le_pi_dist y z 0
      rw [Real.dist_eq] at this
      calc |1 - y 0 - (1 - z 0)| = |y 0 - z 0| := by
            rw [show 1 - y 0 - (1 - z 0) = -(y 0 - z 0) by ring, abs_neg]
        _ ≤ dist y z := this
  · exact dist_le_pi_dist y z 2

-- For `λ, ν_b, ν_e, r ≥ 0`, `b + d > 0` and `η₁ > 0`, the field of a response `q` that takes
-- values in `[0, 1]` on the triangle and is Lipschitz there is Lipschitz on the states whose
-- fractions lie in the triangle and whose `η` lies in `[η₁, η₂]`.
private theorem lipschitzOnWith_field (hlam : 0 ≤ P.lam) (hr : 0 ≤ P.r) (hνb : 0 ≤ P.νb)
    (hνe : 0 ≤ P.νe) (hbd : 0 < P.b + P.d) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) {q : ℝ → ℝ → ℝ}
    (hq01 : ∀ θ ψ, (θ, ψ) ∈ triangle → 0 ≤ q θ ψ ∧ q θ ψ ≤ 1) {L : NNReal}
    (hqL : LipschitzOnWith L (Function.uncurry q) triangle) :
    ∃ K, LipschitzOnWith K (field P q)
      {y | (y 0, y 1) ∈ triangle ∧ η₁ ≤ y 2 ∧ y 2 ≤ η₂} := by
  let S : Set (Fin 3 → ℝ) := {y | (y 0, y 1) ∈ triangle ∧ η₁ ≤ y 2 ∧ y 2 ≤ η₂}
  let K : Set ((Fin 3 → ℝ) × ℝ) :=
    Icc (![0, 0, η₁], 0) (![1, 1, η₂], 1) ∩ {w | w.1 0 + w.1 1 ≤ 1}
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hKmem : ∀ w ∈ K, 0 ≤ w.1 0 ∧ 0 ≤ w.1 1 ∧ w.1 0 + w.1 1 ≤ 1 ∧ η₁ ≤ w.1 2 := by
    rintro w ⟨⟨⟨hl, -⟩, -⟩, h01⟩
    exact ⟨by simpa using hl 0, by simpa using hl 1, h01, by simpa using hl 2⟩
  let Φ : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun w => field P (fun _ _ => w.2) w.1
  obtain ⟨KΦ, hΦ⟩ : ∃ KΦ, LipschitzOnWith KΦ Φ K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc
    intro w hw
    obtain ⟨h0, h1, h01, h2⟩ := hKmem w hw
    have hϱ := (rate_bounds (P := P) hlam hr hνb hνe h0 h1 h01).1
    obtain ⟨K', t, ht, hL⟩ := (contDiffAt_field_param (P := P) (z := w) (by linarith)
      (by linarith)).exists_lipschitzOnWith
    exact ⟨K', t, nhdsWithin_le_nhds ht, hL⟩
  let e : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ := fun y => (y, q (y 0) (y 1))
  have heK : MapsTo e S K := by
    rintro y ⟨⟨h0, h1, h01⟩, h2, h2'⟩
    have hq := hq01 (y 0) (y 1) ⟨h0, h1, h01⟩
    refine ⟨⟨⟨fun i => ?_, hq.1⟩, ⟨fun i => ?_, hq.2⟩⟩, h01⟩ <;> fin_cases i <;> simp <;> linarith
  have hp : LipschitzWith 1 (fun y : Fin 3 → ℝ => (y 0, y 1)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le (dist_le_pi_dist y z 0) (dist_le_pi_dist y z 1)
  have hqS : LipschitzOnWith (L * 1) (fun y : Fin 3 → ℝ => q (y 0) (y 1)) S :=
    hqL.comp hp.lipschitzOnWith fun y hy => hy.1
  have heL : LipschitzOnWith (max 1 (L * 1)) e S := by
    rw [lipschitzOnWith_iff_restrict] at hqS ⊢
    exact (LipschitzWith.subtype_val S).prodMk hqS
  have hfe : ∀ y, field P q y = Φ (e y) := fun y => rfl
  refine ⟨KΦ * max 1 (L * 1), fun a ha c hc => ?_⟩
  have := (hΦ.comp heL heK) ha hc
  simp only [Function.comp] at this
  rwa [← hfe a, ← hfe c] at this

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for `ρ > 1`, a
-- response `q` with values in `[0, 1]` on the triangle and Lipschitz there, `ψ*_e < ψ̄`,
-- `θ₁ > 0` with `θ₁ + ψ̄ ≤ θ*_nv`, and an initial state `(θ₁, ψ₀, η₀)` with `0 ≤ ψ₀ ≤ ψ̄`,
-- `θ₁ + ψ₀ ≤ 1` and `η₀` between `(b - d) / (b + d + λ + ν_b + ν_e + r)` and `(b - d) / (b + d)`,
-- the ODE has a forward solution from it that keeps `θ ≥ θ₁`.
private theorem exists_solution_theta_ge (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : 1 < rho P) {q : ℝ → ℝ → ℝ}
    (hq01 : ∀ θ ψ, (θ, ψ) ∈ triangle → 0 ≤ q θ ψ ∧ q θ ψ ≤ 1) {L : NNReal}
    (hqL : LipschitzOnWith L (Function.uncurry q) triangle) {ψb θ₁ ψ₀ η₀ : ℝ}
    (hψb : psiE P < ψb) (hθ₁ : 0 < θ₁) (hθ₁ψ : θ₁ + ψb ≤ thetaNV P) (hψ₀ : 0 ≤ ψ₀)
    (hψ₀' : ψ₀ ≤ ψb) (hθψ₀ : θ₁ + ψ₀ ≤ 1)
    (hη₀ : (P.b - P.d) / (P.b + P.d + P.lam + (P.νb + P.νe) + P.r) ≤ η₀)
    (hη₀' : η₀ ≤ (P.b - P.d) / (P.b + P.d)) :
    ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = ![θ₁, ψ₀, η₀] ∧ (∀ t, 0 ≤ t → θ₁ ≤ γ t 0) ∧
      ∀ t, 0 ≤ t → HasDerivAt γ (field P q (γ t)) t := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hbd' : 0 < P.b - P.d := by linarith
  have hbdpos : 0 < P.b + P.d := by linarith
  have hθnv : thetaNV P = 1 - 1 / rho P := rfl
  have hρinv0 : 0 < 1 / rho P := by positivity
  set R := P.b + P.d + P.lam + (P.νb + P.νe) + P.r with hR
  have hRge : P.b + P.d ≤ R := by rw [hR]; linarith
  set η₁ := (P.b - P.d) / R with hη₁def
  set η₂ := (P.b - P.d) / (P.b + P.d) with hη₂def
  have hη₁ : 0 < η₁ := div_pos hbd' (by linarith)
  obtain ⟨-, hψEpos, -⟩ := psiE_spec (P := P) hb hνb hνe
  have hψb0 : 0 < ψb := by linarith
  let lo : Fin 3 → ℝ := ![θ₁, 0, η₁]
  let hi : Fin 3 → ℝ := ![thetaNV P, ψb, η₂]
  have hlohi : lo ≤ hi := by
    intro i
    fin_cases i
    · change θ₁ ≤ thetaNV P; linarith
    · change (0 : ℝ) ≤ ψb; linarith
    · change η₁ ≤ η₂; linarith
  have hbox : ∀ y ∈ Icc lo hi, θ₁ ≤ y 0 ∧ y 0 ≤ thetaNV P ∧ 0 ≤ y 1 ∧ y 1 ≤ ψb ∧
      η₁ ≤ y 2 ∧ y 2 ≤ η₂ :=
    fun y hy => ⟨hy.1 0, hy.2 0, hy.1 1, hy.2 1, hy.1 2, hy.2 2⟩
  have hθnv1 : thetaNV P < 1 := by linarith
  have hrT : ∀ y ∈ Icc lo hi, (retract y 0, retract y 1) ∈ triangle ∧
      η₁ ≤ retract y 2 ∧ retract y 2 ≤ η₂ := by
    intro y hy
    obtain ⟨hy0, hy0', hy1, -, hy2, hy2'⟩ := hbox y hy
    have e0 : 0 ≤ retract y 0 := by change 0 ≤ y 0; linarith
    have e1 : 0 ≤ retract y 1 := by
      change 0 ≤ min (y 1) (1 - y 0); exact le_min hy1 (by linarith)
    have e2 : retract y 0 + retract y 1 ≤ 1 := by
      change y 0 + min (y 1) (1 - y 0) ≤ 1; linarith [min_le_right (y 1) (1 - y 0)]
    exact ⟨⟨e0, e1, e2⟩, hy2, hy2'⟩
  obtain ⟨KF, hKF⟩ := lipschitzOnWith_field (P := P) hlam.le hr hνb.le hνe hbdpos hη₁ hq01 hqL
    (η₂ := η₂)
  set G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => field P q (retract y)
  have hGL : LipschitzOnWith (KF * 1) G (Icc lo hi) :=
    hKF.comp lipschitzWith_retract.lipschitzOnWith hrT
  have hin : ∀ y ∈ Icc lo hi, ∀ i, (y i = lo i → 0 ≤ G y i) ∧ (y i = hi i → G y i ≤ 0) := by
    intro y hy i
    obtain ⟨hy0, hy0', hy1, hy1', hy2, hy2'⟩ := hbox y hy
    obtain ⟨⟨ht0, ht1, ht01⟩, ht2, -⟩ := hrT y hy
    have hϱ := rate_bounds (P := P) hlam.le hr hνb.le hνe ht0 ht1 ht01
    have hk : 0 < retract y 2 * rate P (retract y 0) (retract y 1) :=
      mul_pos (by linarith) (by linarith)
    have hr0 : retract y 0 = y 0 := rfl
    have hr1 : retract y 1 = min (y 1) (1 - y 0) := rfl
    have hr2 : retract y 2 = y 2 := rfl
    fin_cases i
    · change (y 0 = θ₁ → 0 ≤ field P q (retract y) 0) ∧
        (y 0 = thetaNV P → field P q (retract y) 0 ≤ 0)
      rw [field_zero hlam]
      have hmin : retract y 1 ≤ ψb := by rw [hr1]; exact (min_le_left _ _).trans hy1'
      refine ⟨fun h => div_nonneg (mul_nonneg ht0 ?_) hk.le, fun h => ?_⟩
      · have : 1 / rho P ≤ 1 - retract y 0 - retract y 1 := by rw [hr0, h]; linarith
        nlinarith [mul_le_mul_of_nonneg_right this hlam.le]
      · apply div_nonpos_of_nonpos_of_nonneg _ hk.le
        apply mul_nonpos_of_nonneg_of_nonpos ht0
        have : 1 - retract y 0 - retract y 1 ≤ 1 / rho P := by rw [hr0, h, hθnv]; linarith
        nlinarith [mul_le_mul_of_nonneg_right this hlam.le]
    · change (y 1 = 0 → 0 ≤ field P q (retract y) 1) ∧
        (y 1 = ψb → field P q (retract y) 1 ≤ 0)
      rw [field_one]
      have hq := hq01 (retract y 0) (retract y 1) ⟨ht0, ht1, ht01⟩
      have ha : 0 ≤ avail P (retract y 1) := by unfold avail; positivity
      have hφ : 0 ≤ 1 - retract y 0 - retract y 1 := by linarith
      refine ⟨fun h => div_nonneg ?_ hk.le, fun h => div_nonpos_of_nonpos_of_nonneg ?_ hk.le⟩
      · have h1 : retract y 1 = 0 := by rw [hr1, h]; exact min_eq_left (by linarith)
        have := mul_nonneg (mul_nonneg hφ hq.1) ha
        rw [h1] at this ⊢
        linarith
      · rcases le_or_gt ψb (1 - y 0) with hcase | hcase
        · have h1 : retract y 1 = ψb := by rw [hr1, h]; exact min_eq_left hcase
          have hneg := (sign_of_lt_psiE hb hνb hνe hψb0.le).2 hψb
          have e1 : (1 - retract y 0 - retract y 1) * q (retract y 0) (retract y 1) ≤
              1 - retract y 1 := by
            have := mul_le_mul_of_nonneg_left hq.2 hφ
            linarith
          have hle := mul_le_mul_of_nonneg_right e1 ha
          rw [h1] at hle ⊢
          linarith
        · have h1 : retract y 1 = 1 - y 0 := by rw [hr1, h]; exact min_eq_right hcase.le
          have hφ0 : 1 - retract y 0 - retract y 1 = 0 := by rw [hr0, h1]; ring
          rw [hφ0, zero_mul, zero_mul, zero_sub, neg_nonpos]
          exact mul_nonneg hb.le ht1
    · change (y 2 = η₁ → 0 ≤ field P q (retract y) 2) ∧
        (y 2 = η₂ → field P q (retract y) 2 ≤ 0)
      rw [field_two, hr2]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, sub_nonneg]
        exact div_le_div_of_nonneg_left hbd'.le (by linarith) hϱ.2
      · rw [h, sub_nonpos]
        exact div_le_div_of_nonneg_left hbd'.le hbdpos hϱ.1
  have hx₀ : ![θ₁, ψ₀, η₀] ∈ Icc lo hi := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact le_rfl
    · exact hψ₀
    · exact hη₀
    · change θ₁ ≤ thetaNV P; linarith
    · exact hψ₀'
    · exact hη₀'
  obtain ⟨γ, hγ0, hγbox, hγ⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hlohi hGL hin 0 hx₀
  have htri : ∀ t, 0 ≤ t → γ t 0 + γ t 1 ≤ 1 := by
    intro t ht
    have hu := MathlibExt.Analysis.ODE.nonneg_of_derivative_nonneg_below_zero
      (u := fun s => 1 - γ s 0 - γ s 1) (u' := fun s => -(G (γ s) 0) - G (γ s) 1)
      (a := 0) (b := t)
      (fun s hs => (((hasDerivAt_pi.1 (hγ s hs.1)) 0).const_sub 1).sub
        ((hasDerivAt_pi.1 (hγ s hs.1)) 1))
      (by rw [hγ0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
      (fun s hs hus => by
        obtain ⟨hy0, hy0', hy1, -, hy2, -⟩ := hbox (γ s) (hγbox s hs.1)
        obtain ⟨⟨ht0, ht1, ht01⟩, ht2, -⟩ := hrT (γ s) (hγbox s hs.1)
        have hϱ := rate_bounds (P := P) hlam.le hr hνb.le hνe ht0 ht1 ht01
        set y := γ s
        have hk : 0 < retract y 2 * rate P (retract y 0) (retract y 1) :=
          mul_pos (by linarith) (by linarith)
        have h1 : retract y 1 = 1 - y 0 :=
          min_eq_right (by linarith [show 1 - y 0 - y 1 ≤ 0 from hus])
        have hφ0 : 1 - retract y 0 - retract y 1 = 0 := by
          rw [h1]; change 1 - y 0 - (1 - y 0) = 0; ring
        change 0 ≤ -(field P q (retract y) 0) - field P q (retract y) 1
        rw [field_zero hlam, field_one, hφ0]
        have e0 : 0 ≤ retract y 0 * (P.r + P.b) /
            (retract y 2 * rate P (retract y 0) (retract y 1)) :=
          div_nonneg (mul_nonneg ht0 (by linarith)) hk.le
        have e1 : 0 ≤ P.b * retract y 1 / (retract y 2 * rate P (retract y 0) (retract y 1)) :=
          div_nonneg (mul_nonneg hb.le ht1) hk.le
        have : -(retract y 0 * (0 * P.lam - P.r - P.b) /
            (retract y 2 * rate P (retract y 0) (retract y 1))) -
            (0 * q (retract y 0) (retract y 1) * avail P (retract y 1) - P.b * retract y 1) /
              (retract y 2 * rate P (retract y 0) (retract y 1)) =
            retract y 0 * (P.r + P.b) / (retract y 2 * rate P (retract y 0) (retract y 1)) +
              P.b * retract y 1 / (retract y 2 * rate P (retract y 0) (retract y 1)) := by ring
        rw [this]
        linarith)
      t ⟨ht, le_rfl⟩
    have hu' : 0 ≤ 1 - γ t 0 - γ t 1 := hu
    linarith
  refine ⟨γ, hγ0, fun t ht => (hbox (γ t) (hγbox t ht)).1, fun t ht => ?_⟩
  have hid : retract (γ t) = γ t := by
    obtain ⟨-, -, hy1, -, -, -⟩ := hbox (γ t) (hγbox t ht)
    funext i
    fin_cases i
    · rfl
    · change min (γ t 1) (1 - γ t 0) = γ t 1
      exact min_eq_left (by linarith [htri t ht])
    · rfl
  have := hγ t ht
  change HasDerivAt γ (field P q (retract (γ t))) t at this
  rwa [hid] at this

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ > 1` and
-- `ψ*_e < θ*_nv`, no state with `θ = 0` is an attractor of the field of a response `q` that
-- takes values in `[0, 1]` on the triangle and is Lipschitz there: forward solutions that start
-- as close to the state as wanted keep `θ ≥ θ₁ > 0` (`exists_solution_theta_ge`).
theorem not_isAttractor_theta_zero (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : 1 < rho P)
    (hψθ : psiE P < thetaNV P) {q : ℝ → ℝ → ℝ}
    (hq01 : ∀ θ ψ, (θ, ψ) ∈ triangle → 0 ≤ q θ ψ ∧ q θ ψ ≤ 1) {L : NNReal}
    (hqL : LipschitzOnWith L (Function.uncurry q) triangle) {x : Fin 3 → ℝ} (hx0 : x 0 = 0) :
    ¬ IsAttractorOf (field P q) x := by
  rintro ⟨hreg, h0, -, δ, hδ, hatt⟩
  obtain ⟨hb, hρ, -⟩ := std_facts hlam hr hd hbd
  have hbd' : 0 < P.b - P.d := by linarith
  have hbdpos : 0 < P.b + P.d := by linarith
  obtain ⟨-, h2, h3⟩ := field_eq_zero_cases hlam hr hd hbd hνb hνe hreg h0
  obtain ⟨-, hx1, hx01, -⟩ := hreg
  have hθnv1 : thetaNV P < 1 := by
    have : 0 < 1 / rho P := by positivity
    simp only [thetaNV]; linarith
  have hx1le : x 1 ≤ psiE P := by
    by_contra hlt
    push Not at hlt
    have hneg := (sign_of_lt_psiE hb hνb hνe hx1).2 hlt
    rw [hx0, sub_zero] at h2
    have hq := hq01 0 (x 1) ⟨le_rfl, hx1, by linarith [hx01, hx0]⟩
    have ha : 0 ≤ avail P (x 1) := by unfold avail; positivity
    have h1x : 0 ≤ 1 - x 1 := by linarith [hx0]
    have : (1 - x 1) * q 0 (x 1) * avail P (x 1) ≤ (1 - x 1) * avail P (x 1) := by
      have := mul_le_mul_of_nonneg_left hq.2 (mul_nonneg h1x ha)
      linarith
    linarith
  set ψb := (psiE P + thetaNV P) / 2 with hψb
  set θ₁ := min (δ / 2) ((thetaNV P - ψb) / 2) with hθ₁
  have hθ₁pos : 0 < θ₁ := lt_min (by linarith) (by linarith)
  have hθ₁δ : θ₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hθ₁ψ : θ₁ + ψb ≤ thetaNV P := by
    have := min_le_right (δ / 2) ((thetaNV P - ψb) / 2); linarith
  have hϱx := rate_bounds (P := P) hlam.le hr hνb.le hνe le_rfl hx1 (by linarith [hx01, hx0])
  have hx2 : x 2 = (P.b - P.d) / rate P 0 (x 1) := by rw [h3, hx0]
  obtain ⟨γ, hγ0, hγθ, hγ⟩ := exists_solution_theta_ge (P := P) hlam hr hd hbd hνb hνe hρ1
    hq01 hqL (ψb := ψb) (θ₁ := θ₁) (ψ₀ := x 1) (η₀ := x 2) (by linarith) hθ₁pos hθ₁ψ hx1
    (by linarith) (by linarith)
    (by rw [hx2]; exact div_le_div_of_nonneg_left hbd'.le (by linarith) hϱx.2)
    (by rw [hx2]; exact div_le_div_of_nonneg_left hbd'.le hbdpos hϱx.1)
  have hγreg : γ 0 ∈ region := by
    rw [hγ0]
    refine ⟨hθ₁pos.le, hx1, ?_, ?_⟩
    · change θ₁ + x 1 ≤ 1; linarith
    · change 0 < x 2
      rw [hx2]; exact div_pos hbd' (by linarith)
  have hγdist : dist (γ 0) x < δ := by
    rw [hγ0, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simp [hx0, abs_of_pos hθ₁pos, hθ₁δ]
    · simp [hδ]
    · simp [hδ]
  have hlim := tendsto_pi_nhds.1 (hatt γ hγ hγreg hγdist) 0
  rw [hx0] at hlim
  have hge : θ₁ ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => hγθ t ht)
  linarith

/-! ### The disease-free state at `ρ = 1` -/

-- `η* = (b - d) / (b + d + ν_b)`, the size variable at the disease-free state of the
-- non-vaccinating response.
noncomputable def etaStar (P : Params) : ℝ := (P.b - P.d) / (P.b + P.d + P.νb)

-- `F(0) = (0, 0, η*)`.
theorem freeState_zero_eq : freeState (P := P) 0 = ![0, 0, etaStar P] := by
  have h : psiEc (P := P) 0 = 0 := by simp [psiEc]
  funext i
  fin_cases i <;> simp [freeState, h, etaStar, rate, avail]

-- For `λ, ν_b, ν_e, r ≥ 0`, `b > d ≥ 0`, `0 ≤ θ, ψ ≤ a` and `a ≤ 1/2`, the value `(b - d) / ϱ` of
-- the size variable's equilibrium differs from `η*` by at most `2 a L (b - d) / (b + d)²`, where
-- `L = λ + ν_b + ν_e + r`.
private theorem abs_sub_etaStar_le (hlam : 0 ≤ P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 ≤ P.νb) (hνe : 0 ≤ P.νe) {a θ ψ : ℝ} (ha2 : a ≤ 1 / 2)
    (hθ : 0 ≤ θ) (hθa : θ ≤ a) (hψ : 0 ≤ ψ) (hψa : ψ ≤ a) :
    |(P.b - P.d) / rate P θ ψ - etaStar P| ≤
      (P.b - P.d) * (2 * a * (P.lam + P.νb + P.νe + P.r)) / (P.b + P.d) ^ 2 := by
  have hbd' : 0 < P.b + P.d := by linarith
  obtain ⟨hϱlo, -⟩ := rate_bounds (P := P) hlam hr hνb hνe hθ hψ (by linarith)
  have hϱ0 : rate P 0 0 = P.b + P.d + P.νb := by simp [rate, avail]
  have hϱpos : 0 < rate P θ ψ := by linarith
  have h0pos : 0 < P.b + P.d + P.νb := by linarith
  have hφ : 0 ≤ 1 - θ - ψ := by linarith
  have hφ1 : 1 - θ - ψ ≤ 1 := by linarith
  -- `|ϱ(θ, ψ) - ϱ(0, 0)| ≤ 2 a L`
  have hdiff : |rate P θ ψ - (P.b + P.d + P.νb)| ≤ 2 * a * (P.lam + P.νb + P.νe + P.r) := by
    have e : rate P θ ψ - (P.b + P.d + P.νb) =
        P.lam * θ * (1 - θ - ψ) - P.νb * (θ + ψ) + P.νe * ψ * (1 - θ - ψ) + P.r * θ := by
      simp only [rate, avail]; ring
    rw [e, abs_le]
    have h1 : P.lam * θ * (1 - θ - ψ) ≤ P.lam * a := by
      have := mul_le_mul hθa hφ1 hφ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hlam]
    have h2 : P.νe * ψ * (1 - θ - ψ) ≤ P.νe * a := by
      have := mul_le_mul hψa hφ1 hφ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hνe]
    have h3 : P.r * θ ≤ P.r * a := mul_le_mul_of_nonneg_left hθa hr
    have h4 : P.νb * (θ + ψ) ≤ P.νb * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) hνb
    have h5 : 0 ≤ P.lam * θ * (1 - θ - ψ) := mul_nonneg (mul_nonneg hlam hθ) hφ
    have h6 : 0 ≤ P.νe * ψ * (1 - θ - ψ) := mul_nonneg (mul_nonneg hνe hψ) hφ
    have h7 : 0 ≤ P.r * θ := mul_nonneg hr hθ
    have h8 : 0 ≤ P.νb * (θ + ψ) := mul_nonneg hνb (by linarith)
    have ha0 : 0 ≤ a := hθ.trans hθa
    constructor <;> nlinarith [mul_nonneg hlam ha0, mul_nonneg hνe ha0, mul_nonneg hr ha0,
      mul_nonneg hνb ha0]
  have e : (P.b - P.d) / rate P θ ψ - etaStar P =
      (P.b - P.d) * ((P.b + P.d + P.νb) - rate P θ ψ) /
        (rate P θ ψ * (P.b + P.d + P.νb)) := by
    simp only [etaStar]
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < P.b - P.d),
    abs_of_pos (mul_pos hϱpos h0pos), abs_sub_comm]
  have hden : (P.b + P.d) ^ 2 ≤ rate P θ ψ * (P.b + P.d + P.νb) := by
    rw [sq]; exact mul_le_mul hϱlo (by linarith) hbd'.le hϱpos.le
  calc (P.b - P.d) * |rate P θ ψ - (P.b + P.d + P.νb)| / (rate P θ ψ * (P.b + P.d + P.νb))
      ≤ (P.b - P.d) * |rate P θ ψ - (P.b + P.d + P.νb)| / (P.b + P.d) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity) hden
    _ ≤ (P.b - P.d) * (2 * a * (P.lam + P.νb + P.νe + P.r)) / (P.b + P.d) ^ 2 := by
        gcongr

-- The box `[0, a] × [0, a] × [η* - e, η* + e]`.
private noncomputable def boxLo (P : Params) (e : ℝ) : Fin 3 → ℝ := ![0, 0, etaStar P - e]

private noncomputable def boxHi (P : Params) (a e : ℝ) : Fin 3 → ℝ := ![a, a, etaStar P + e]

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ = 1`,
-- for `0 < a ≤ 1/2` and `0 < e < η*` with `2 a L (b - d) ≤ e (b + d)²` (`L = λ + ν_b + ν_e + r`),
-- every forward solution of the field of the non-vaccinating response that starts in the box
-- `[0, a] × [0, a] × [η* - e, η* + e]` stays in it: it is the solution trapped in the box
-- (`exists_forward_solution_in_Icc`), by the tube bootstrap (`TubeBootstrap.tube_bootstrap`) with
-- the field Lipschitz on a closed thickening of the box.
private theorem mem_box_of_rho_eq_one (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : rho P = 1) {a e : ℝ}
    (ha : 0 < a) (ha2 : a ≤ 1 / 2) (he : 0 < e) (heη : e < etaStar P)
    (hae : (P.b - P.d) * (2 * a * (P.lam + P.νb + P.νe + P.r)) ≤ e * (P.b + P.d) ^ 2)
    {γ : ℝ → Fin 3 → ℝ} (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (field P (fun _ _ => 0) (γ t)) t)
    (hγ0 : γ 0 ∈ Icc (boxLo P e) (boxHi P a e)) :
    ∀ t, 0 ≤ t → γ t ∈ Icc (boxLo P e) (boxHi P a e) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hbd' : 0 < P.b + P.d := by linarith
  have hlamrb : P.lam = P.r + P.b := by rw [← hρl, hρ1, div_one, one_mul]
  set F := field P (fun _ _ => 0) with hFdef
  set B := Icc (boxLo P e) (boxHi P a e) with hBdef
  have hbox : ∀ y ∈ B, 0 ≤ y 0 ∧ y 0 ≤ a ∧ 0 ≤ y 1 ∧ y 1 ≤ a ∧ etaStar P - e ≤ y 2 ∧
      y 2 ≤ etaStar P + e :=
    fun y hy => ⟨hy.1 0, hy.2 0, hy.1 1, hy.2 1, hy.1 2, hy.2 2⟩
  -- the open set where the field is `C¹`
  set U : Set (Fin 3 → ℝ) := {y | 0 < y 2} ∩ {y | 0 < rate P (y 0) (y 1)} with hUdef
  have hUo : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_apply 2)
    · apply isOpen_lt continuous_const
      unfold rate avail
      fun_prop
  have hBU : B ⊆ U := by
    intro y hy
    obtain ⟨h0, h0', h1, h1', h2, -⟩ := hbox y hy
    exact ⟨show 0 < y 2 by linarith,
      rate_pos hlam.le hr hνb.le hνe (by linarith) h0 h1 (by linarith)⟩
  have hBc : IsCompact B := isCompact_Icc
  obtain ⟨m₁, hm₁, hm₁U⟩ := hBc.exists_cthickening_subset_open hUo hBU
  obtain ⟨m₂, hm₂, hm₂c⟩ := hBc.exists_isCompact_cthickening
  set m := min m₁ m₂ with hm
  have hmpos : 0 < m := lt_min hm₁ hm₂
  have hKc : IsCompact (Metric.cthickening m B) :=
    hm₂c.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) B)
  have hKU : Metric.cthickening m B ⊆ U :=
    (Metric.cthickening_mono (min_le_left _ _) B).trans hm₁U
  obtain ⟨KL, hKL⟩ : ∃ KL, LipschitzOnWith KL F (Metric.cthickening m B) := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc
    intro y hy
    obtain ⟨h2, hϱ⟩ := hKU hy
    obtain ⟨K', t, ht, hL⟩ := (contDiffAt_field_zero (P := P) h2.ne' hϱ.ne').exists_lipschitzOnWith
    exact ⟨K', t, nhdsWithin_le_nhds ht, hL⟩
  have hFB : LipschitzOnWith KL F B := hKL.mono (Metric.self_subset_cthickening B)
  -- the field points into the box
  have hin : ∀ y ∈ B, ∀ i, (y i = boxLo P e i → 0 ≤ F y i) ∧ (y i = boxHi P a e i → F y i ≤ 0) := by
    intro y hy i
    obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := hbox y hy
    have hϱ := rate_bounds (P := P) hlam.le hr hνb.le hνe h0 h1 (by linarith)
    have hk : 0 < y 2 * rate P (y 0) (y 1) := mul_pos (by linarith) (by linarith)
    fin_cases i
    · change (y 0 = 0 → 0 ≤ F y 0) ∧ (y 0 = a → F y 0 ≤ 0)
      rw [hFdef, field_zero hlam]
      have e0 : y 0 * ((1 - y 0 - y 1) * P.lam - P.r - P.b) = -(P.lam * y 0 * (y 0 + y 1)) := by
        rw [hlamrb]; ring
      rw [e0]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [h]; simp
      · apply div_nonpos_of_nonpos_of_nonneg _ hk.le
        have : 0 ≤ P.lam * y 0 * (y 0 + y 1) := by positivity
        linarith
    · change (y 1 = 0 → 0 ≤ F y 1) ∧ (y 1 = a → F y 1 ≤ 0)
      rw [hFdef, field_one]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [h]; simp
      · apply div_nonpos_of_nonpos_of_nonneg _ hk.le
        have : 0 ≤ P.b * y 1 := mul_nonneg hb.le h1
        simp only [mul_zero, zero_mul, zero_sub, neg_nonpos]
        exact this
    · change (y 2 = etaStar P - e → 0 ≤ F y 2) ∧ (y 2 = etaStar P + e → F y 2 ≤ 0)
      rw [hFdef, field_two]
      have habs := abs_sub_etaStar_le (P := P) hlam.le hr hd hbd hνb.le hνe ha2 h0 h0' h1 h1'
      have hle : (P.b - P.d) * (2 * a * (P.lam + P.νb + P.νe + P.r)) / (P.b + P.d) ^ 2 ≤ e := by
        rw [div_le_iff₀ (by positivity)]; exact hae
      rw [abs_le] at habs
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> linarith [habs.1, habs.2]
  obtain ⟨γ', hγ'0, hγ'B, hγ'⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc (fun i => by
      fin_cases i
      · exact ha.le
      · exact ha.le
      · change etaStar P - e ≤ etaStar P + e; linarith) hFB hin 0 hγ0
  intro t ht
  have hcont' : ContinuousOn γ' (Icc 0 t) :=
    fun s hs => (hγ' s hs.1).continuousAt.continuousWithinAt
  have hcont : ContinuousOn γ (Icc 0 t) :=
    fun s hs => (hγ s hs.1).continuousAt.continuousWithinAt
  have hTB := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap (v := fun _ => F) (f := γ')
    (g := γ) (g' := fun s => F (γ s)) (K := KL) (ε := 0) (δ := 0) (margin := m) (T := t) ht le_rfl
    hmpos (by rw [gronwallBound_ε0_δ0]; exact hmpos)
    (fun s hs => hKL.mono (Metric.closedBall_subset_cthickening (hγ'B s hs.1) m)) hcont'
    (fun s hs => (hγ' s hs.1).hasDerivWithinAt) hcont
    (fun s hs _ => ⟨(hγ s hs.1).hasDerivWithinAt, by rw [dist_self]⟩)
    (by rw [hγ'0, dist_self])
  have hd0 := (hTB t ⟨ht, le_rfl⟩).2
  rw [gronwallBound_ε0_δ0] at hd0
  have heq : γ t = γ' t := (dist_le_zero.1 hd0).symm
  rw [heq]
  exact hγ'B t ht

-- A function `u` with `u' = w - u` on `[0, ∞)`, where `w → L`, tends to `L`: from a time `T` on
-- where `|w - L| < ε / 2`, `u - L - ε / 2` and `L - ε / 2 - u` decay like `e^{-(t - T)}`
-- (`le_exp_mul_of_hasDerivWithinAt_Ici`).
private theorem tendsto_of_hasDerivAt_sub {u w : ℝ → ℝ} {L : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (w t - u t) t) (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hw (ε / 2) (by positivity)
  set T := max T₁ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hwT : ∀ s, 0 ≤ s → |w (T + s) - L| < ε / 2 := fun s hs => by
    have := hT₁ (T + s) (by linarith [le_max_left T₁ 0])
    rwa [Real.dist_eq] at this
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt (fun s => u (T + s)) (w (T + s) - u (T + s)) s :=
    fun s hs => (hu (T + s) (by linarith)).comp_const_add T s
  -- the upper and lower estimates
  have hup : ∀ s, 0 ≤ s →
      u (T + s) - L - ε / 2 ≤ Real.exp (-1 * s) * (u (T + 0) - L - ε / 2) := fun s hs =>
    le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => u (T + s) - L - ε / 2)
      (u' := fun s => w (T + s) - u (T + s))
      (fun s hs => (((hderiv s hs).sub_const L).sub_const (ε / 2)).hasDerivWithinAt)
      (fun s hs => by have := (abs_lt.1 (hwT s hs)).2; linarith) hs
  have hlo : ∀ s, 0 ≤ s →
      L - ε / 2 - u (T + s) ≤ Real.exp (-1 * s) * (L - ε / 2 - u (T + 0)) := fun s hs =>
    le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => L - ε / 2 - u (T + s))
      (u' := fun s => -(w (T + s) - u (T + s)))
      (fun s hs => ((hderiv s hs).const_sub (L - ε / 2)).hasDerivWithinAt)
      (fun s hs => by have := (abs_lt.1 (hwT s hs)).1; linarith) hs
  -- `e^{-s} c → 0`
  have hexp : ∀ c : ℝ, ∀ᶠ s in atTop, Real.exp (-1 * s) * c < ε / 2 := by
    intro c
    have : Tendsto (fun s : ℝ => Real.exp (-1 * s) * c) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const c)
      simp only [zero_mul] at h
      exact h.congr fun s => by ring_nf
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨S, hS⟩ := (eventually_atTop.1 ((hexp (u (T + 0) - L - ε / 2)).and
    (hexp (L - ε / 2 - u (T + 0)))))
  refine ⟨T + max S 0, fun t ht => ?_⟩
  have hs : 0 ≤ t - T := by linarith [le_max_right S 0]
  have hsS : S ≤ t - T := by linarith [le_max_left S 0]
  have h1 := hup (t - T) hs
  have h2 := hlo (t - T) hs
  obtain ⟨h3, h4⟩ := hS (t - T) hsS
  rw [show T + (t - T) = t by ring] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ = 1`, a
-- forward solution of the field of the non-vaccinating response that stays in a box
-- `[0, a] × [0, a] × [η* - e, η* + e]` with `a ≤ 1/2` and `0 < e < η*` tends to `(0, 0, η*)`:
-- `ψ' ≤ -c ψ` makes `ψ` decay exponentially, `θ` is nonincreasing with `θ' ≤ -c' θ²`, so it
-- tends to `0`, and `η' = (b - d) / ϱ - η` with `(b - d) / ϱ → η*`.
private theorem tendsto_of_mem_box (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : rho P = 1) {a e : ℝ}
    (ha2 : a ≤ 1 / 2) (he : 0 < e) (heη : e < etaStar P) {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, 0 ≤ t → HasDerivAt γ (field P (fun _ _ => 0) (γ t)) t)
    (hB : ∀ t, 0 ≤ t → γ t ∈ Icc (boxLo P e) (boxHi P a e)) :
    Tendsto γ atTop (𝓝 ![0, 0, etaStar P]) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hlamrb : P.lam = P.r + P.b := by rw [← hρl, hρ1, div_one, one_mul]
  set F := field P (fun _ _ => 0) with hFdef
  have hbox : ∀ t, 0 ≤ t → 0 ≤ γ t 0 ∧ γ t 0 ≤ a ∧ 0 ≤ γ t 1 ∧ γ t 1 ≤ a ∧
      etaStar P - e ≤ γ t 2 ∧ γ t 2 ≤ etaStar P + e :=
    fun t ht => ⟨(hB t ht).1 0, (hB t ht).2 0, (hB t ht).1 1, (hB t ht).2 1, (hB t ht).1 2,
      (hB t ht).2 2⟩
  set R := P.b + P.d + P.lam + (P.νb + P.νe) + P.r with hR
  set ηM := etaStar P + e with hηM
  have hRpos : 0 < R := by rw [hR]; linarith
  have hηMpos : 0 < ηM := by linarith
  have hk : ∀ t, 0 ≤ t → 0 < γ t 2 * rate P (γ t 0) (γ t 1) ∧
      γ t 2 * rate P (γ t 0) (γ t 1) ≤ ηM * R := by
    intro t ht
    obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := hbox t ht
    obtain ⟨hϱl, hϱu⟩ := rate_bounds (P := P) hlam.le hr hνb.le hνe h0 h1 (by linarith)
    have hη0 : 0 < γ t 2 := by linarith
    exact ⟨mul_pos hη0 (by linarith), mul_le_mul h2' hϱu (by linarith) hηMpos.le⟩
  have hd0 : ∀ t, 0 ≤ t → HasDerivAt (fun s => γ s 0) (F (γ t) 0) t :=
    fun t ht => hasDerivAt_pi.1 (hγ t ht) 0
  have hd1 : ∀ t, 0 ≤ t → HasDerivAt (fun s => γ s 1) (F (γ t) 1) t :=
    fun t ht => hasDerivAt_pi.1 (hγ t ht) 1
  have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => γ s 2) (F (γ t) 2) t :=
    fun t ht => hasDerivAt_pi.1 (hγ t ht) 2
  -- `ψ → 0`
  set c := P.b / (ηM * R) with hc
  have hψ : Tendsto (fun t => γ t 1) atTop (𝓝 0) := by
    have hle : ∀ t, 0 ≤ t → γ t 1 ≤ Real.exp (-c * t) * γ 0 1 := fun t ht =>
      le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => γ s 1) (u' := fun s => F (γ s) 1)
        (fun s hs => (hd1 s hs).hasDerivWithinAt) (fun s hs => by
          obtain ⟨-, -, h1, -, -, -⟩ := hbox s hs
          obtain ⟨hk0, hk1⟩ := hk s hs
          rw [hFdef, field_one]
          simp only [mul_zero, zero_mul, zero_sub, neg_div]
          have : P.b * γ s 1 / (ηM * R) ≤ P.b * γ s 1 / (γ s 2 * rate P (γ s 0) (γ s 1)) :=
            div_le_div_of_nonneg_left (mul_nonneg hb.le h1) hk0 hk1
          have e : c * γ s 1 = P.b * γ s 1 / (ηM * R) := by rw [hc]; ring
          linarith) ht
    have hlim : Tendsto (fun t => Real.exp (-c * t) * γ 0 1) atTop (𝓝 0) := by
      have hcpos : 0 < c := div_pos hb (mul_pos hηMpos hRpos)
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hcpos)).mul_const (γ 0 1)
      simp only [zero_mul] at h
      exact h.congr fun t => by simp [Function.comp, neg_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      ((eventually_ge_atTop 0).mono fun t ht => (hbox t ht).2.2.1)
      ((eventually_ge_atTop 0).mono fun t ht => hle t ht)
  -- `θ → 0`
  set c' := P.lam / (ηM * R) with hc'
  have hc'pos : 0 < c' := div_pos hlam (mul_pos hηMpos hRpos)
  have hθ' : ∀ t, 0 ≤ t → F (γ t) 0 ≤ -(c' * γ t 0 ^ 2) := by
    intro t ht
    obtain ⟨h0, -, h1, -, -, -⟩ := hbox t ht
    obtain ⟨hk0, hk1⟩ := hk t ht
    rw [hFdef, field_zero hlam]
    have e0 : γ t 0 * ((1 - γ t 0 - γ t 1) * P.lam - P.r - P.b) =
        -(P.lam * γ t 0 * (γ t 0 + γ t 1)) := by rw [hlamrb]; ring
    rw [e0, neg_div]
    have h3 : P.lam * γ t 0 ^ 2 ≤ P.lam * γ t 0 * (γ t 0 + γ t 1) := by
      have := mul_nonneg (mul_nonneg hlam.le h0) h1
      nlinarith
    have h4 : P.lam * γ t 0 ^ 2 / (ηM * R) ≤
        P.lam * γ t 0 * (γ t 0 + γ t 1) / (γ t 2 * rate P (γ t 0) (γ t 1)) :=
      (div_le_div_of_nonneg_left (by positivity) hk0 hk1).trans
        (div_le_div_of_nonneg_right h3 hk0.le)
    have e : c' * γ t 0 ^ 2 = P.lam * γ t 0 ^ 2 / (ηM * R) := by rw [hc']; ring
    linarith
  have hθ'0 : ∀ t, 0 ≤ t → F (γ t) 0 ≤ 0 := fun t ht => by
    have := hθ' t ht; nlinarith [sq_nonneg (γ t 0)]
  have hcont0 : ContinuousOn (fun s => γ s 0) (Ici 0) :=
    fun s hs => (hd0 s hs).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun s => γ s 0) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont0
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hd0 x (le_of_lt hx)).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact hθ'0 x (le_of_lt hx))
  have hθ : Tendsto (fun t => γ t 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₁, ht₁, hlt⟩ : ∃ t₁, 0 ≤ t₁ ∧ γ t₁ 0 < ε := by
      by_contra hcon
      push Not at hcon
      have hw : AntitoneOn (fun s => γ s 0 + c' * ε ^ 2 * s) (Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (hcont0.add (continuous_const.mul continuous_id).continuousOn)
          (fun x hx => by
            rw [interior_Ici] at hx
            exact ((hd0 x (le_of_lt hx)).add
              ((hasDerivAt_id x).const_mul (c' * ε ^ 2))).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            have h1 := hθ' x (le_of_lt hx)
            have h2 := hcon x (le_of_lt hx)
            have h3 : ε ^ 2 ≤ γ x 0 ^ 2 := pow_le_pow_left₀ hε.le h2 2
            have h4 : c' * ε ^ 2 ≤ c' * γ x 0 ^ 2 := mul_le_mul_of_nonneg_left h3 hc'pos.le
            simp only [mul_one]
            linarith)
      set T := (γ 0 0 + 1) / (c' * ε ^ 2) with hT
      have hcε : 0 < c' * ε ^ 2 := by positivity
      have hT0 : 0 ≤ T := div_nonneg (by linarith [(hbox 0 le_rfl).1]) hcε.le
      have := hw (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show T ∈ Ici 0 from hT0) hT0
      simp only [mul_zero, add_zero] at this
      have hTe : c' * ε ^ 2 * T = γ 0 0 + 1 := by rw [hT]; field_simp
      have := (hbox T hT0).1
      linarith
    refine ⟨t₁, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbox t (ht₁.trans ht)).1]
    exact lt_of_le_of_lt (hanti (show t₁ ∈ Ici 0 from ht₁) (show t ∈ Ici 0 from ht₁.trans ht) ht)
      hlt
  -- `η → η*`
  have hg : Tendsto (fun t => (P.b - P.d) / rate P (γ t 0) (γ t 1)) atTop (𝓝 (etaStar P)) := by
    have hϱ0 : rate P 0 0 = P.b + P.d + P.νb := by simp [rate, avail]
    have hcont : ContinuousAt (fun p : ℝ × ℝ => (P.b - P.d) / rate P p.1 p.2) (0, 0) := by
      apply ContinuousAt.div continuousAt_const
      · unfold rate avail; fun_prop
      · change rate P 0 0 ≠ 0; rw [hϱ0]; linarith
    have h := hcont.tendsto.comp (hθ.prodMk_nhds hψ)
    have hval : (P.b - P.d) / rate P (0, 0).1 (0, 0).2 = etaStar P := by
      simp only [hϱ0, etaStar]
    rw [hval] at h
    exact h
  have hη : Tendsto (fun t => γ t 2) atTop (𝓝 (etaStar P)) :=
    tendsto_of_hasDerivAt_sub (fun t ht => by
      have := hd2 t ht
      rwa [hFdef, field_two] at this) hg
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa using hθ
  · simpa using hψ
  · simpa using hη

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ = 1`,
-- the disease-free state `(0, 0, η*)` is an attractor of the field of the non-vaccinating
-- response, although it is not hyperbolic: small boxes around it trap the forward solutions
-- that start in them (`mem_box_of_rho_eq_one`), which tend to it (`tendsto_of_mem_box`).
theorem isAttractorOf_zero_of_rho_eq_one (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : rho P = 1) :
    IsAttractorOf (field P (fun _ _ => 0)) ![0, 0, etaStar P] := by
  have hbd' : 0 < P.b + P.d := by linarith
  have hη : 0 < etaStar P := div_pos (by linarith) (by linarith)
  set L := P.lam + P.νb + P.νe + P.r with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  -- a box of each size
  have hchoice : ∀ ε > 0, ∃ a e : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 < e ∧ e < etaStar P ∧
      (P.b - P.d) * (2 * a * L) ≤ e * (P.b + P.d) ^ 2 ∧ a < ε ∧ e < ε := by
    intro ε hε
    set e := min (ε / 2) (etaStar P / 2) with he
    have hepos : 0 < e := lt_min (by linarith) (by linarith)
    have hden : 0 < (P.b - P.d) * (2 * L) + 1 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ P.b - P.d) (by linarith : (0 : ℝ) ≤ 2 * L)
      linarith
    set a := min (min (1 / 2) (ε / 2)) (e * (P.b + P.d) ^ 2 / ((P.b - P.d) * (2 * L) + 1))
      with ha
    have hapos : 0 < a := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
    refine ⟨a, e, hapos, (min_le_left _ _).trans (min_le_left _ _), hepos,
      (min_le_right _ _).trans_lt (by linarith), ?_,
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith),
      (min_le_left _ _).trans_lt (by linarith)⟩
    have h1 : a ≤ e * (P.b + P.d) ^ 2 / ((P.b - P.d) * (2 * L) + 1) := min_le_right _ _
    rw [le_div_iff₀ hden] at h1
    have h2 : 0 ≤ a := hapos.le
    nlinarith
  -- nearby states of the region lie in the box
  have hmem : ∀ a e : ℝ, ∀ y ∈ region, dist y ![0, 0, etaStar P] < min a e →
      y ∈ Icc (boxLo P e) (boxHi P a e) := by
    intro a e y hy hdist
    obtain ⟨hy0, hy1, -, -⟩ := hy
    have hc : ∀ i, dist (y i) ((![0, 0, etaStar P] : Fin 3 → ℝ) i) < min a e :=
      fun i => (dist_le_pi_dist y ![0, 0, etaStar P] i).trans_lt hdist
    have h0 : dist (y 0) 0 < a := (lt_min_iff.1 (hc 0)).1
    have h1 : dist (y 1) 0 < a := (lt_min_iff.1 (hc 1)).1
    have h2 : dist (y 2) (etaStar P) < e := (lt_min_iff.1 (hc 2)).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy1] at h1
    rw [Real.dist_eq, abs_lt] at h2
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact hy0
    · exact hy1
    · change etaStar P - e ≤ y 2; linarith [h2.1]
    · exact h0.le
    · exact h1.le
    · change y 2 ≤ etaStar P + e; linarith [h2.2]
  refine ⟨⟨le_rfl, le_rfl, by norm_num, hη⟩, ?_, fun ε hε => ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [field, etaStar, rate, avail]
  · obtain ⟨a, e, ha, ha2, he, heη, hae, haε, heε⟩ := hchoice ε hε
    refine ⟨min a e, lt_min ha he, fun γ hγ hγ0 hdist t ht => ?_⟩
    have hB := mem_box_of_rho_eq_one hlam hr hd hbd hνb hνe hρ1 ha ha2 he heη hae hγ
      (hmem a e _ hγ0 hdist) t ht
    rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · have h3 := hB.1 0
      have h4 := hB.2 0
      change 0 ≤ γ t 0 at h3
      change γ t 0 ≤ a at h4
      change dist (γ t 0) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
    · have h3 := hB.1 1
      have h4 := hB.2 1
      change 0 ≤ γ t 1 at h3
      change γ t 1 ≤ a at h4
      change dist (γ t 1) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
    · have h3 := hB.1 2
      have h4 := hB.2 2
      change etaStar P - e ≤ γ t 2 at h3
      change γ t 2 ≤ etaStar P + e at h4
      change dist (γ t 2) (etaStar P) < ε
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨a, e, ha, ha2, he, heη, hae, -, -⟩ := hchoice 1 one_pos
    refine ⟨min a e, lt_min ha he, fun γ hγ hγ0 hdist => ?_⟩
    exact tendsto_of_mem_box hlam hr hd hbd hνb hνe hρ1 ha2 he heη hγ
      (mem_box_of_rho_eq_one hlam hr hd hbd hνb hνe hρ1 ha ha2 he heη hae hγ
        (hmem a e _ hγ0 hdist))

/-! ### Best responses, incentives and the follow-the-crowd responses -/

-- The best responses are the minimizers over `[0, 1]` of the utility.
theorem bestResponses_eq_minimizers (k : ℕ) (θ ψ : ℝ) :
    bestResponses P C k θ ψ =
      {q | q ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fun q' => utility P C k q' θ ψ) (Icc 0 1) q} := rfl

-- A positive net cost of vaccinating makes `0` the unique best response.
theorem bestResponses_eq_zero {k : ℕ} {θ ψ : ℝ} (h : 0 < incentive P C k θ ψ) :
    bestResponses P C k θ ψ = {0} :=
  PrematureVaccineESS.affineBestResponses_eq_zero h

-- A negative net cost of vaccinating makes `1` the unique best response.
theorem bestResponses_eq_one {k : ℕ} {θ ψ : ℝ} (h : incentive P C k θ ψ < 0) :
    bestResponses P C k θ ψ = {1} :=
  PrematureVaccineESS.affineBestResponses_eq_one h

-- A unique best response is `0` with a positive net cost or `1` with a negative one.
theorem eq_of_bestResponses_eq_singleton {k : ℕ} {θ ψ q : ℝ}
    (h : bestResponses P C k θ ψ = {q}) :
    (q = 0 ∧ 0 < incentive P C k θ ψ) ∨ (q = 1 ∧ incentive P C k θ ψ < 0) :=
  PrematureVaccineESS.eq_of_affineBestResponses_eq_singleton h

-- For `λ ≥ 0`, `ν_b > 0`, `ν_e ≥ 0` and `c_{v_2}, c̄_{v_2} > 0`, along states with `ψ ≥ 0` that
-- tend to `x` with `θ(x), ψ(x) ≥ 0`, the net cost of vaccinating tends to that at `x`.
theorem tendsto_incentive (hlam : 0 ≤ P.lam) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe)
    (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ) {l : Filter ℝ} {y : ℝ → Fin 3 → ℝ}
    {x : Fin 3 → ℝ} (hy : Tendsto y l (𝓝 x)) (hy1 : ∀ᶠ ε in l, 0 ≤ y ε 1) (hx0 : 0 ≤ x 0)
    (hx1 : 0 ≤ x 1) :
    Tendsto (fun ε => incentive P C k (y ε 0) (y ε 1)) l (𝓝 (incentive P C k (x 0) (x 1))) := by
  have h0 := tendsto_pi_nhds.1 hy 0
  have h1 := tendsto_pi_nhds.1 hy 1
  have hside : Tendsto (fun ε => PrematureVaccineESS.sideEffectCost (toPrematureCosts C) (y ε 1))
      l (𝓝 (PrematureVaccineESS.sideEffectCost (toPrematureCosts C) (x 1))) :=
    (PrematureVaccineESS.continuousWithinAt_sideEffectCost (C := toPrematureCosts C) hcv2 hcvBar
      hx1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hy1⟩)
  have hden : P.lam * x 0 + avail P (x 1) ≠ 0 := by
    unfold avail; have := mul_nonneg hlam hx0; have := mul_nonneg hνe hx1; linarith
  have hprob : Tendsto (fun ε => infectionProb P (y ε 0) (y ε 1)) l
      (𝓝 (infectionProb P (x 0) (x 1))) := by
    unfold infectionProb avail at *
    exact (h0.const_mul P.lam).div ((h0.const_mul P.lam).add
      (tendsto_const_nhds.add (h1.const_mul P.νe))) hden
  unfold incentive
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hside)).sub
    (hprob.mul tendsto_const_nhds)).sub tendsto_const_nhds)

-- The follow-the-crowd response `min {β ψ, 1}`.
noncomputable abbrev fc (β : ℝ) : ℝ → ℝ → ℝ := response (fun _ ψ => ψ) β

-- For `β ≥ 0`, the follow-the-crowd response takes values in `[0, 1]` on the triangle.
theorem fc_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (θ ψ : ℝ) (h : (θ, ψ) ∈ triangle) :
    0 ≤ fc β θ ψ ∧ fc β θ ψ ≤ 1 :=
  ⟨le_min (mul_nonneg hβ h.2.1) zero_le_one, min_le_right _ _⟩

-- For `β ≥ 0`, the follow-the-crowd response is Lipschitz.
theorem lipschitzWith_fc {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith (Real.toNNReal β) (Function.uncurry (fc β)) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [Function.uncurry_apply_pair, fc, response, Real.dist_eq,
    Real.coe_toNNReal _ hβ]
  calc |min (β * b) 1 - min (β * d) 1| ≤ max |β * b - β * d| |(1 : ℝ) - 1| :=
        abs_min_sub_min_le_max _ _ _ _
    _ = β * |b - d| := by
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg hβ]
    _ ≤ β * dist (a, b) (c, d) := by
        apply mul_le_mul_of_nonneg_left _ hβ
        rw [Prod.dist_eq, Real.dist_eq]
        exact le_max_right _ _

/-! ### Branches of equilibria and evolutionarily stable limits -/

-- For `b, ν_b > 0`, `ν_e ≥ 0`, `c ≥ 0` and `ϱ(F(c)) ≠ 0`, `F` is continuous at `c`.
theorem continuousAt_freeState (hb : 0 < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) {c : ℝ}
    (hc : 0 ≤ c) (hϱ : rate P 0 (psiEc (P := P) c) ≠ 0) :
    ContinuousAt (freeState (P := P)) c := by
  have hden := psiEc_den_pos (P := P) hb hνb hνe hc
  have hψ : ContinuousAt (fun c : ℝ => psiEc (P := P) c) c := by
    unfold psiEc
    refine ContinuousAt.div (by fun_prop) ?_ hden.ne'
    exact (by fun_prop : ContinuousAt (fun c : ℝ => P.b + c * P.νb - c * P.νe) c).add
      (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
  have hR : ContinuousAt (fun c : ℝ => rate P 0 (psiEc (P := P) c)) c := by
    unfold rate avail
    fun_prop
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact continuousAt_const
  · exact hψ
  · exact continuousAt_const.div hR hϱ

-- For `b ρ - c ν_e ≠ 0` and `ϱ(E(c)) ≠ 0`, `E` is continuous at `c`.
theorem continuousAt_endemicState {c : ℝ} (hden : P.b * rho P - c * P.νe ≠ 0)
    (hϱ : rate P (thetaNV P - psiOc (P := P) c) (psiOc (P := P) c) ≠ 0) :
    ContinuousAt (endemicState (P := P)) c := by
  have hψ : ContinuousAt (fun c : ℝ => psiOc (P := P) c) c := by
    unfold psiOc
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hR : ContinuousAt (fun c : ℝ =>
      rate P (thetaNV P - psiOc (P := P) c) (psiOc (P := P) c)) c := by
    unfold rate avail
    have := hψ
    fun_prop
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact continuousAt_const.sub hψ
  · exact hψ
  · exact continuousAt_const.div hR hϱ

-- `ψ_e(0) = 0` and `ψ_o(0) = 0`.
theorem psiEc_zero : psiEc (P := P) 0 = 0 := by simp [psiEc]

theorem psiOc_zero : psiOc (P := P) 0 = 0 := by simp [psiOc]

-- `ε p → 0` and `(1 - ε) + ε p → 1` as `ε → 0⁺`.
private theorem tendsto_mul_right_zero (p : ℝ) :
    Tendsto (fun ε : ℝ => ε * p) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun ε : ℝ => ε * p) (𝓝 0) (𝓝 (0 * p)) :=
    (continuous_id.mul continuous_const).tendsto 0
  rw [zero_mul] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this

private theorem tendsto_mix_one (p : ℝ) :
    Tendsto (fun ε : ℝ => (1 - ε) * 1 + ε * p) (𝓝[>] 0) (𝓝 1) := by
  set f : ℝ → ℝ := fun ε => (1 - ε) * 1 + ε * p with hf
  have : Tendsto f (𝓝 0) (𝓝 (f 0)) := (by fun_prop : Continuous f).tendsto 0
  have hf0 : f 0 = 1 := by simp [hf]
  rw [hf0] at this
  exact tendsto_nhdsWithin_of_tendsto_nhds this

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, if `ρ ≤ 1` and `h(0, 0) > 0`, the non-vaccinating response `π(0)` is an
-- ESSS at `F(0) = (0, 0, η*)`; the mutants' branch is `F(ε p)`. When `ρ = 1`, `F(0)` is the
-- attractor of `isAttractorOf_zero_of_rho_eq_one`, which is not hyperbolic.
theorem isESSS_zero_free (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ)
    (hρ1 : rho P ≤ 1) (hh : 0 < incentive P C k 0 0) :
    IsESSS P C k (fc 0) (freeState (P := P) 0) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hresp : ∀ θ ψ, fc 0 θ ψ = 0 := fun θ ψ => by simp [response]
  have hmix : ∀ p ε θ ψ, mixResponse (fc 0) p ε θ ψ = ε * p := fun p ε θ ψ => by
    simp [mixResponse, hresp]
  have hx0 : freeState (P := P) 0 0 = 0 := rfl
  have hx1 : freeState (P := P) 0 1 = 0 := psiEc_zero
  have hrb : 0 < P.r + P.b := by linarith
  have hle : P.lam ≤ P.r + P.b := by
    have := hρ1; rw [rho, div_le_one hrb] at this; exact this
  -- `F(c)` is an attractor of every response that is the constant `c ≥ 0` everywhere
  have hatt : ∀ c, 0 ≤ c → ∀ q : ℝ → ℝ → ℝ, (∀ θ ψ, q θ ψ = c) →
      IsAttractorOf (field P q) (freeState (P := P) c) := by
    intro c hc q hq
    by_cases hcase : (1 - psiEc (P := P) c) * P.lam - P.r - P.b < 0
    · exact freeState_isAttractor hlam hr hd hbd hνb hνe hc hcase
        (Eventually.of_forall fun y => hq _ _)
    · push Not at hcase
      have hc0 : c = 0 := by
        by_contra hne
        have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
        have hψpos : 0 < psiEc (P := P) c :=
          div_pos (by positivity) (psiEc_den_pos (P := P) hb hνb hνe hc)
        nlinarith [mul_pos hψpos hlam]
      subst hc0
      rw [psiEc_zero, sub_zero, one_mul] at hcase
      have hρeq : rho P = 1 := by
        rw [rho, show P.lam = P.r + P.b by linarith, div_self hrb.ne']
      have hq0 : q = fun _ _ => 0 := funext fun θ => funext fun ψ => hq θ ψ
      rw [hq0, freeState_zero_eq]
      exact isAttractorOf_zero_of_rho_eq_one hlam hr hd hbd hνb hνe hρeq
  refine ⟨hatt 0 le_rfl _ hresp, ?_, fun p hp => ?_⟩
  · rw [hx0, hx1, hresp]
    exact bestResponses_eq_zero hh
  have hϱ : rate P 0 (psiEc (P := P) 0) ≠ 0 :=
    (rate_pos hlam.le hr hνb.le hνe (by linarith) le_rfl (by rw [psiEc_zero])
      (by rw [psiEc_zero]; norm_num)).ne'
  have hy : Tendsto (fun ε => freeState (P := P) (ε * p)) (𝓝[>] 0)
      (𝓝 (freeState (P := P) 0)) :=
    (continuousAt_freeState hb hνb hνe le_rfl hϱ).tendsto.comp (tendsto_mul_right_zero p)
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ freeState (P := P) (ε * p) 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (psiEc_spec (P := P) hb hνb hνe (mul_nonneg (le_of_lt hε) hp.1)).2.1
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hνb hνe hcv2 hcvBar k hy hy1
    (by rw [hx0]) (by rw [hx1])
  rw [hx0, hx1] at hinc
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < incentive P C k (freeState (P := P) (ε * p) 0)
      (freeState (P := P) (ε * p) 1) := hinc.eventually (lt_mem_nhds hh)
  refine ⟨fun ε => freeState (P := P) (ε * p), hy, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hpos] with ε hε hposε
  have hεp : 0 ≤ ε * p := mul_nonneg (le_of_lt hε) hp.1
  refine ⟨hatt _ hεp _ (hmix p ε), ?_⟩
  rw [hx0, hx1, hresp]
  exact bestResponses_eq_zero hposε

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, if `ρ > 1` and `h_i > 0`, the non-vaccinating response `π(0)` is an
-- ESSS at `E(0) = (θ*_nv, 0, η)`; the mutants' branch is `E(ε p)`.
theorem isESSS_zero_endemic (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ)
    (hρ1 : 1 < rho P) (hhi : 0 < hI P C k) :
    IsESSS P C k (fc 0) (endemicState (P := P) 0) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hresp : ∀ θ ψ, fc 0 θ ψ = 0 := fun θ ψ => by simp [response]
  have hmix : ∀ p ε θ ψ, mixResponse (fc 0) p ε θ ψ = ε * p := fun p ε θ ψ => by
    simp [mixResponse, hresp]
  have hρinv : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
  have hρinv0 : 0 < 1 / rho P := by positivity
  have hθnv : 0 < thetaNV P := by simp only [thetaNV]; linarith
  have hx0 : endemicState (P := P) 0 0 = thetaNV P := by
    simp [endemicState, psiOc_zero]
  have hx1 : endemicState (P := P) 0 1 = 0 := by simp [endemicState, psiOc_zero]
  have hbρ : 0 < P.b * rho P := mul_pos hb hρ
  refine ⟨endemicState_isAttractor hlam hr hd hbd hνb hνe le_rfl (by simpa using hbρ)
    (by rw [psiOc_zero, sub_zero]; exact hθnv) (Eventually.of_forall fun y => hresp _ _), ?_,
    fun p hp => ?_⟩
  · rw [hresp, hx0, hx1]
    exact bestResponses_eq_zero hhi
  have hϱ : rate P (thetaNV P - psiOc (P := P) 0) (psiOc (P := P) 0) ≠ 0 :=
    (rate_pos hlam.le hr hνb.le hνe (by linarith) (by rw [psiOc_zero, sub_zero]; exact hθnv.le)
      (by rw [psiOc_zero])
      (by rw [psiOc_zero, sub_zero, sub_zero]; simp only [thetaNV]; linarith)).ne'
  have hy : Tendsto (fun ε => endemicState (P := P) (ε * p)) (𝓝[>] 0)
      (𝓝 (endemicState (P := P) 0)) :=
    (continuousAt_endemicState (by simpa using hbρ.ne') hϱ).tendsto.comp
      (tendsto_mul_right_zero p)
  have hcν : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * p * P.νe < P.b * rho P := by
    have : Tendsto (fun ε : ℝ => ε * p * P.νe) (𝓝[>] 0) (𝓝 (0 * P.νe)) :=
      (tendsto_mul_right_zero p).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hbρ)
  have hθev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < endemicState (P := P) (ε * p) 0 := by
    have := (tendsto_pi_nhds.1 hy 0)
    rw [hx0] at this
    exact this.eventually (lt_mem_nhds hθnv)
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ endemicState (P := P) (ε * p) 1 := by
    filter_upwards [self_mem_nhdsWithin, hcν] with ε hε hcνε
    exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hε) hp.1) hνb.le) (by linarith)
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hνb hνe hcv2 hcvBar k hy hy1
    (by rw [hx0]; exact hθnv.le) (by rw [hx1])
  rw [hx0, hx1] at hinc
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < incentive P C k (endemicState (P := P) (ε * p) 0)
      (endemicState (P := P) (ε * p) 1) := hinc.eventually (lt_mem_nhds hhi)
  refine ⟨fun ε => endemicState (P := P) (ε * p), hy, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hcν, hθev, hpos] with ε hε hcνε hθε hposε
  refine ⟨endemicState_isAttractor hlam hr hd hbd hνb hνe (mul_nonneg (le_of_lt hε) hp.1)
    hcνε hθε (Eventually.of_forall fun y => hmix _ _ _ _), ?_⟩
  rw [hresp]
  exact bestResponses_eq_zero hposε

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, if `(1 - ψ*_e) λ < r + b`, `h_v < 0` and `β ψ*_e > 1`, the
-- follow-the-crowd response `π(β)` is an ESSS at `F(1) = (0, ψ*_e, η)`; the mutants' branch is
-- `F((1 - ε) + ε p)`.
theorem isESSS_one_free (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ)
    {β : ℝ} (hβ : 1 < β * psiE P) (hA : (1 - psiE P) * P.lam - P.r - P.b < 0)
    (hhv : hV P C k < 0) : IsESSS P C k (fc β) (freeState (P := P) 1) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  have hψE : psiE P = psiEc (P := P) 1 := psiE_eq hb hνb hνe
  obtain ⟨-, hψEpos, hψE1⟩ := psiE_spec (P := P) hb hνb hνe
  have hx0 : freeState (P := P) 1 0 = 0 := rfl
  have hx1 : freeState (P := P) 1 1 = psiE P := hψE.symm
  have hq : ∀ᶠ y in 𝓝 (freeState (P := P) 1), fc β (y 0) (y 1) = 1 :=
    PrematureVaccineESS.eventually_response_eq_one (s := fun _ ψ => ψ) (by fun_prop)
      (by show 1 < β * freeState (P := P) 1 1; rw [hx1]; exact hβ)
  have hq1 : fc β (freeState (P := P) 1 0) (freeState (P := P) 1 1) = 1 := hq.self_of_nhds
  refine ⟨freeState_isAttractor hlam hr hd hbd hνb hνe zero_le_one (by rw [← hψE]; exact hA) hq,
    ?_, fun p hp => ?_⟩
  · rw [hq1, hx0, hx1]
    exact bestResponses_eq_one hhv
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hq
  have hϱ : rate P 0 (psiEc (P := P) 1) ≠ 0 :=
    (rate_pos hlam.le hr hνb.le hνe (by linarith) le_rfl (by rw [← hψE]; exact hψEpos.le)
      (by rw [← hψE]; linarith)).ne'
  have hy : Tendsto (fun ε => freeState (P := P) ((1 - ε) * 1 + ε * p)) (𝓝[>] 0)
      (𝓝 (freeState (P := P) 1)) :=
    (continuousAt_freeState hb hνb hνe zero_le_one hϱ).tendsto.comp (tendsto_mix_one p)
  have hcpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - ε) * 1 + ε * p :=
    (tendsto_mix_one p).eventually (lt_mem_nhds one_pos)
  have hAev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 - psiEc (P := P) ((1 - ε) * 1 + ε * p)) * P.lam - P.r - P.b < 0 := by
    have h1 := tendsto_pi_nhds.1 hy 1
    have : Tendsto (fun ε => (1 - freeState (P := P) ((1 - ε) * 1 + ε * p) 1) * P.lam - P.r - P.b)
        (𝓝[>] 0) (𝓝 ((1 - freeState (P := P) 1 1) * P.lam - P.r - P.b)) :=
      (((tendsto_const_nhds.sub h1).mul_const _).sub_const _).sub_const _
    rw [hx1] at this
    exact this.eventually (gt_mem_nhds hA)
  have hUev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), freeState (P := P) ((1 - ε) * 1 + ε * p) ∈ U :=
    hy.eventually (hUo.mem_nhds hxU)
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ freeState (P := P) ((1 - ε) * 1 + ε * p) 1 := by
    filter_upwards [hcpos] with ε hε
    exact (psiEc_spec (P := P) hb hνb hνe hε.le).2.1
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hνb hνe hcv2 hcvBar k hy hy1
    (by rw [hx0]) (by rw [hx1]; exact hψEpos.le)
  rw [hx0, hx1] at hinc
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      incentive P C k (freeState (P := P) ((1 - ε) * 1 + ε * p) 0)
        (freeState (P := P) ((1 - ε) * 1 + ε * p) 1) < 0 :=
    hinc.eventually (gt_mem_nhds hhv)
  refine ⟨fun ε => freeState (P := P) ((1 - ε) * 1 + ε * p), hy, ?_⟩
  filter_upwards [hcpos, hAev, hUev, hneg] with ε hcε hAε hUε hnegε
  refine ⟨freeState_isAttractor hlam hr hd hbd hνb hνe hcε.le hAε ?_, ?_⟩
  · filter_upwards [hUo.mem_nhds hUε] with z hz
    simp only [mixResponse]
    rw [hU z hz]
  · rw [hq1]
    exact bestResponses_eq_one hnegε

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, if `ρ > 1`, `ν_e < b ρ - ν_b / θ*_nv`, `h^o_v < 0` and `β ψ*_o > 1`,
-- the follow-the-crowd response `π(β)` is an ESSS at `E(1) = (θ*_o, ψ*_o, η)`; the mutants'
-- branch is `E((1 - ε) + ε p)`.
theorem isESSS_one_endemic (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) (k : ℕ)
    (hρ1 : 1 < rho P) (hT : P.νe < threshold P) {β : ℝ} (hβ : 1 < β * psiO P)
    (hhvo : hVo P C k < 0) : IsESSS P C k (fc β) (endemicState (P := P) 1) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  obtain ⟨hψO, hθO⟩ := (psiO_thetaO_pos_iff (P := P) hνb hρ1).2 hT
  obtain ⟨hx0, hx1⟩ := endemicState_one (P := P)
  have hden : 0 < P.b * rho P - P.νe := by
    by_contra h
    push Not at h
    have : psiO P ≤ 0 := div_nonpos_of_nonneg_of_nonpos hνb.le h
    linarith
  have hq : ∀ᶠ y in 𝓝 (endemicState (P := P) 1), fc β (y 0) (y 1) = 1 :=
    PrematureVaccineESS.eventually_response_eq_one (s := fun _ ψ => ψ) (by fun_prop)
      (by show 1 < β * endemicState (P := P) 1 1; rw [hx1]; exact hβ)
  have hq1 : fc β (endemicState (P := P) 1 0) (endemicState (P := P) 1 1) = 1 := hq.self_of_nhds
  have hθ1 : 0 < thetaNV P - psiOc (P := P) 1 := by
    have : endemicState (P := P) 1 0 = thetaNV P - psiOc (P := P) 1 := rfl
    rw [← this, hx0]; exact hθO
  refine ⟨endemicState_isAttractor hlam hr hd hbd hνb hνe zero_le_one (by linarith) hθ1 hq,
    ?_, fun p hp => ?_⟩
  · rw [hq1, hx0, hx1]
    exact bestResponses_eq_one hhvo
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hq
  have hψ1 : psiOc (P := P) 1 = psiO P := by simp [psiOc, psiO]
  have hϱ : rate P (thetaNV P - psiOc (P := P) 1) (psiOc (P := P) 1) ≠ 0 :=
    (rate_pos hlam.le hr hνb.le hνe (by linarith) hθ1.le (by rw [hψ1]; exact hψO.le)
      (by
        have : 1 / rho P > 0 := by positivity
        simp only [thetaNV]; linarith)).ne'
  have hy : Tendsto (fun ε => endemicState (P := P) ((1 - ε) * 1 + ε * p)) (𝓝[>] 0)
      (𝓝 (endemicState (P := P) 1)) :=
    (continuousAt_endemicState (by linarith) hϱ).tendsto.comp (tendsto_mix_one p)
  have hcpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (1 - ε) * 1 + ε * p :=
    (tendsto_mix_one p).eventually (lt_mem_nhds one_pos)
  have hcν : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((1 - ε) * 1 + ε * p) * P.νe < P.b * rho P := by
    have : Tendsto (fun ε : ℝ => ((1 - ε) * 1 + ε * p) * P.νe) (𝓝[>] 0) (𝓝 (1 * P.νe)) :=
      (tendsto_mix_one p).mul_const _
    rw [one_mul] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have hθev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < endemicState (P := P) ((1 - ε) * 1 + ε * p) 0 := by
    have := tendsto_pi_nhds.1 hy 0
    rw [hx0] at this
    exact this.eventually (lt_mem_nhds hθO)
  have hUev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), endemicState (P := P) ((1 - ε) * 1 + ε * p) ∈ U :=
    hy.eventually (hUo.mem_nhds hxU)
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ endemicState (P := P) ((1 - ε) * 1 + ε * p) 1 := by
    filter_upwards [hcpos, hcν] with ε hε hcνε
    exact div_nonneg (mul_nonneg hε.le hνb.le) (by linarith)
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hνb hνe hcv2 hcvBar k hy hy1
    (by rw [hx0]; exact hθO.le) (by rw [hx1]; exact hψO.le)
  rw [hx0, hx1] at hinc
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      incentive P C k (endemicState (P := P) ((1 - ε) * 1 + ε * p) 0)
        (endemicState (P := P) ((1 - ε) * 1 + ε * p) 1) < 0 :=
    hinc.eventually (gt_mem_nhds hhvo)
  refine ⟨fun ε => endemicState (P := P) ((1 - ε) * 1 + ε * p), hy, ?_⟩
  filter_upwards [hcpos, hcν, hθev, hUev, hneg] with ε hcε hcνε hθε hUε hnegε
  refine ⟨endemicState_isAttractor hlam hr hd hbd hνb hνe hcε.le hcνε hθε ?_, ?_⟩
  · filter_upwards [hUo.mem_nhds hUε] with z hz
    simp only [mixResponse]
    rw [hU z hz]
  · rw [hq1]
    exact bestResponses_eq_one hnegε

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), when `ρ > 1`, an
-- ESSS of a follow-the-crowd response `π(β)`, `β ≥ 0`, has the limit `(θ*_nv, 0)` with `h_i > 0`,
-- the limit `(0, ψ*_e)` with `h_v < 0` and `ν_e ≥ b ρ - ν_b / θ*_nv`, or the limit `(θ*_o, ψ*_o)`
-- with `θ*_o > 0`, `h^o_v < 0` and `ν_e < b ρ - ν_b / θ*_nv`.
theorem isESSS_cases (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hρ1 : 1 < rho P) {k : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {x : Fin 3 → ℝ} (h : IsESSS P C k (fc β) x) :
    (x 0 = thetaNV P ∧ x 1 = 0 ∧ 0 < hI P C k ∧ fc β (x 0) (x 1) = 0) ∨
      (x 0 = 0 ∧ x 1 = psiE P ∧ hV P C k < 0 ∧ threshold P ≤ P.νe ∧ fc β (x 0) (x 1) = 1) ∨
      (x 0 = thetaO P ∧ x 1 = psiO P ∧ 0 < thetaO P ∧ hVo P C k < 0 ∧ P.νe < threshold P ∧
        fc β (x 0) (x 1) = 1) := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  obtain ⟨hatt, hbest, -⟩ := h
  have hreg := hatt.1
  obtain ⟨hx0n, hx1n, hx01, -⟩ := hreg
  obtain ⟨hA, h2, -⟩ := field_eq_zero_cases hlam hr hd hbd hνb hνe hatt.1 hatt.2.1
  have hlam' : P.lam ≠ 0 := hlam.ne'
  have hrb : P.r + P.b ≠ 0 := by linarith
  have hθnv : ∀ θ, (1 - θ - 0) * P.lam - P.r - P.b = 0 → θ = thetaNV P := by
    intro θ hθ
    simp only [thetaNV, rho, one_div_div]
    field_simp
    linarith
  rcases eq_of_bestResponses_eq_singleton hbest with ⟨hq0, hpos⟩ | ⟨hq1, hneg⟩
  · rw [hq0, mul_zero, zero_mul, zero_sub, neg_eq_zero] at h2
    have hx1 : x 1 = 0 := (mul_eq_zero.1 h2).resolve_left hb.ne'
    rcases hA with hx0 | hA
    · exact absurd hatt (not_isAttractor_origin hlam hr hd hbd hνb hνe hρ1
        (fun θ => by simp [response]) hx0 hx1)
    · rw [hx1] at hA
      have hx0 := hθnv _ hA
      refine Or.inl ⟨hx0, hx1, ?_, hq0⟩
      have e : hI P C k = incentive P C k (x 0) (x 1) := by rw [hI, hx0, hx1]
      rw [e]
      exact hpos
  · rw [hq1, mul_one] at h2
    by_cases hx0 : x 0 = 0
    · rw [hx0, sub_zero] at h2
      have hx1 : x 1 = psiE P := by
        obtain ⟨hlt, hgt⟩ := sign_of_lt_psiE (P := P) hb hνb hνe hx1n
        rcases lt_trichotomy (x 1) (psiE P) with h' | h' | h'
        · have := hlt h'; linarith
        · exact h'
        · have := hgt h'; linarith
      refine Or.inr (Or.inl ⟨hx0, hx1, ?_, ?_, hq1⟩)
      · have e : hV P C k = incentive P C k (x 0) (x 1) := by rw [hV, hx0, hx1]
        rw [e]
        exact hneg
      · by_contra hT
        push Not at hT
        have hψθ := ((threshold_iff (P := P) hb hνb hνe hρ1).2).1 hT
        exact not_isAttractor_theta_zero hlam hr hd hbd hνb hνe hρ1 hψθ (fc_mem_Icc hβ)
          (lipschitzWith_fc hβ).lipschitzOnWith hx0 hatt
    · have hA' := hA.resolve_left hx0
      have hφ : 1 - x 0 - x 1 = 1 / rho P := by
        have : (1 - x 0 - x 1) * P.lam = 1 / rho P * P.lam := by rw [hρl]; linarith
        exact mul_right_cancel₀ hlam' this
      rw [hφ] at h2
      have hψeq : x 1 * (P.b * rho P - P.νe) = P.νb := by
        unfold avail at h2
        field_simp at h2
        linarith
      have hden : P.b * rho P - P.νe ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hψeq; linarith
      have hx1 : x 1 = psiO P := by
        simp only [psiO]; field_simp; linarith
      have hx0' : x 0 = thetaO P := by
        simp only [thetaO, thetaNV, ← hx1]; linarith
      have hθpos : 0 < thetaO P := by
        rw [← hx0']; exact lt_of_le_of_ne hx0n (Ne.symm hx0)
      have hψpos : 0 < psiO P := by
        rw [← hx1]
        rcases hx1n.eq_or_lt with h' | h'
        · rw [← h', zero_mul] at hψeq; linarith
        · exact h'
      refine Or.inr (Or.inr ⟨hx0', hx1, hθpos, ?_, ?_, hq1⟩)
      · have e : hVo P C k = incentive P C k (x 0) (x 1) := by rw [hVo, hx0', hx1]
        rw [e]
        exact hneg
      · exact (psiO_thetaO_pos_iff (P := P) hνb hρ1).1 ⟨hψpos, hθpos⟩

/-! ### The number of vaccinated influencers -/

-- For `c_{v_2}, c̄_{v_2} > 0` and `ψ ≥ 0`, the net cost of vaccinating is antitone in `k` when
-- `c_f` is monotone.
theorem incentive_antitone (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) {θ ψ : ℝ} (hψ : 0 ≤ ψ)
    (hcf : Monotone C.cf) : Antitone fun k => incentive P C k θ ψ := by
  intro k k' hkk'
  have hS := PrematureVaccineESS.sideEffectCost_pos (C := toPrematureCosts C) hcv2 hcvBar hψ
  have hdiv : (k : ℝ) / C.M ≤ (k' : ℝ) / C.M :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hkk') (Nat.cast_nonneg _)
  have := hcf hkk'
  simp only [incentive]
  nlinarith

-- For `c_{v_2}, c̄_{v_2} > 0` and `ψ ≥ 0`, the net cost of vaccinating is strictly antitone in `k`
-- when `c_f` is strictly monotone.
theorem incentive_strictAnti (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) {θ ψ : ℝ} (hψ : 0 ≤ ψ)
    (hcf : StrictMono C.cf) : StrictAnti fun k => incentive P C k θ ψ := by
  intro k k' hkk'
  have hS := PrematureVaccineESS.sideEffectCost_pos (C := toPrematureCosts C) hcv2 hcvBar hψ
  have hdiv : (k : ℝ) / C.M ≤ (k' : ℝ) / C.M :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hkk'.le) (Nat.cast_nonneg _)
  have := hcf hkk'
  simp only [incentive]
  nlinarith

/-- **Complete eradication in the vaccination game with dynamic vaccine availability.** When `k`
influencers are vaccinated, complete eradication holds when every ESSS (`IsESSS`) of a
follow-the-crowd response `min {β ψ, 1}` with `β ≥ 0` has a limit state with infected fraction
`θ = 0` (no ESSS is endemic) and some such ESSS has a limit state with `θ = 0` (an ESSS is
eradicating).

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3.1, "Complete Eradication" (the event `E`: no
attractor with a non-zero infected fraction is evolutionarily stable, and some vaccine-response
leading to the eradicating attractor is). -/
def CompleteEradication (P : Params) (C : Costs) (k : ℕ) : Prop :=
  (∀ β, 0 ≤ β → ∀ x, IsESSS P C k (fc β) x → x 0 = 0) ∧
    ∃ β, 0 ≤ β ∧ ∃ x, IsESSS P C k (fc β) x ∧ x 0 = 0

/-! ### The three kinds of limits, and their coexistence -/

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, `ρ > 1` and `h_i > 0`, `π(0)` is an ESSS with `q* = 0` at a state with
-- fractions `(θ*_nv, 0)`.
private theorem exists_nonvaccinating (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar)
    (k : ℕ) (hρ1 : 1 < rho P) (hhi : 0 < hI P C k) :
    ∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x ∧ fc 0 (x 0) (x 1) = 0 :=
  ⟨endemicState (P := P) 0, by simp [endemicState, psiOc_zero],
    by simp [endemicState, psiOc_zero],
    isESSS_zero_endemic hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hhi, by simp [response]⟩

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, `ρ > 1`, `h_v < 0` and `ν_e > b ρ - ν_b / θ*_nv`, some `π(β)`,
-- `β ≥ 0`, is an ESSS with `q* = 1` at a state with fractions `(0, ψ*_e)`.
private theorem exists_eradicating (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar)
    (k : ℕ) (hρ1 : 1 < rho P) (hhv : hV P C k < 0) (hT : threshold P < P.νe) :
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = psiE P ∧ IsESSS P C k (fc β) x ∧
      fc β (x 0) (x 1) = 1 := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  obtain ⟨-, hψEpos, -⟩ := psiE_spec (P := P) hb hνb hνe
  have hθψ := ((threshold_iff (P := P) hb hνb hνe hρ1).1).1 hT
  have hA : (1 - psiE P) * P.lam - P.r - P.b < 0 := by
    have : (1 - psiE P) * P.lam < 1 / rho P * P.lam := by
      apply mul_lt_mul_of_pos_right _ hlam; simp only [thetaNV] at hθψ; linarith
    linarith
  have hβ : 1 < 2 / psiE P * psiE P := by rw [div_mul_cancel₀ _ hψEpos.ne']; norm_num
  have hx1 : freeState (P := P) 1 1 = psiE P := (psiE_eq hb hνb hνe).symm
  refine ⟨2 / psiE P, by positivity, freeState (P := P) 1, rfl, hx1,
    isESSS_one_free hlam hr hd hbd hνb hνe hcv2 hcvBar k hβ hA hhv, ?_⟩
  change min (2 / psiE P * freeState (P := P) 1 1) 1 = 1
  rw [hx1]; exact min_eq_right hβ.le

-- Under the standing hypotheses (`λ, ν_b > 0`, `ν_e ≥ 0`, `r, d ≥ 0`, `b > d`), for
-- `c_{v_2}, c̄_{v_2} > 0`, `ρ > 1`, `h^o_v < 0` and `ν_e < b ρ - ν_b / θ*_nv`, some `π(β)`,
-- `β ≥ 0`, is an ESSS with `q* = 1` at a state with fractions `(θ*_o, ψ*_o)`, and `θ*_o > 0`.
private theorem exists_cooccurring (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar)
    (k : ℕ) (hρ1 : 1 < rho P) (hhvo : hVo P C k < 0) (hT : P.νe < threshold P) :
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = thetaO P ∧ x 1 = psiO P ∧ IsESSS P C k (fc β) x ∧
      fc β (x 0) (x 1) = 1 ∧ 0 < thetaO P := by
  obtain ⟨hψO, hθO⟩ := (psiO_thetaO_pos_iff (P := P) hνb hρ1).2 hT
  obtain ⟨hx0, hx1⟩ := endemicState_one (P := P)
  have hβ : 1 < 2 / psiO P * psiO P := by rw [div_mul_cancel₀ _ hψO.ne']; norm_num
  refine ⟨2 / psiO P, by positivity, endemicState (P := P) 1, hx0, hx1,
    isESSS_one_endemic hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hT hβ hhvo, ?_, hθO⟩
  change min (2 / psiO P * endemicState (P := P) 1 1) 1 = 1
  rw [hx1]; exact min_eq_right hβ.le

-- A non-vaccinating ESSS can coexist with an eradicating one: for the rates `λ = 4`, `r = d = 0`,
-- `b = 1`, `ν_b = 3`, `ν_e = 1` (`ρ = 4`, `θ*_nv = 3/4`, `b ρ - ν_b / θ*_nv = 0 < ν_e`) and the
-- costs `c_{v_1} = 0`, `c_{v_2} = 1`, `c̄_{v_2} = 10`, `c_i = 2`, `c_f = 5`, `M = 1`, with `k = 0`,
-- `h_i = 4 > 0` and `h_v ≤ 1 / ψ*_e - 5 < 0`, since `ψ*_e > θ*_nv`.
private theorem coexist_eradicating : ∃ (P : Params) (C : Costs) (k : ℕ),
    (0 < P.lam ∧ 0 ≤ P.r ∧ 0 ≤ P.d ∧ P.d < P.b ∧ 0 < P.νb ∧ 0 ≤ P.νe ∧ 0 < C.cv2 ∧
      0 < C.cvBar) ∧ 1 < rho P ∧
    (∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x ∧
      fc 0 (x 0) (x 1) = 0) ∧
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = psiE P ∧ IsESSS P C k (fc β) x ∧
      fc β (x 0) (x 1) = 1 := by
  set P : Params := ⟨4, 0, 1, 0, 3, 1⟩ with hP
  set C : Costs := ⟨0, 1, 10, 2, fun _ => 5, 1⟩ with hC
  have hρ : rho P = 4 := by norm_num [rho, hP]
  have hθnv : thetaNV P = 3 / 4 := by norm_num [thetaNV, rho, hP]
  have hT : threshold P < P.νe := by norm_num [threshold, thetaNV, rho, hP]
  have hhi : 0 < hI P C 0 := by
    norm_num [hI, incentive, thetaNV, rho, infectionProb, avail,
      PrematureVaccineESS.sideEffectCost, toPrematureCosts, hP, hC]
  have hψ : 3 / 4 < psiE P := by
    have := ((threshold_iff (P := P) (by norm_num [hP]) (by norm_num [hP]) (by norm_num [hP])
      (by rw [hρ]; norm_num)).1).1 hT
    rwa [hθnv] at this
  have hhv : hV P C 0 < 0 := by
    have hne : psiE P ≠ 0 := by linarith
    have hS : PrematureVaccineESS.sideEffectCost (toPrematureCosts C) (psiE P) < 4 / 3 := by
      simp only [PrematureVaccineESS.sideEffectCost, hne, ↓reduceIte, toPrematureCosts, hC]
      refine (min_le_right _ _).trans_lt ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
    simp only [hV, incentive, infectionProb, mul_zero, zero_div, zero_mul, sub_zero]
    norm_num [hC] at hS ⊢
    linarith
  have hstd : 0 < P.lam ∧ 0 ≤ P.r ∧ 0 ≤ P.d ∧ P.d < P.b ∧ 0 < P.νb ∧ 0 ≤ P.νe ∧ 0 < C.cv2 ∧
      0 < C.cvBar := by norm_num [hP, hC]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hstd
  have hρ1 : 1 < rho P := by rw [hρ]; norm_num
  exact ⟨P, C, 0, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hρ1,
    exists_nonvaccinating h1 h2 h3 h4 h5 h6 h7 h8 0 hρ1 hhi,
    exists_eradicating h1 h2 h3 h4 h5 h6 h7 h8 0 hρ1 hhv hT⟩

-- A non-vaccinating ESSS can coexist with a co-occurring one: for the rates `λ = 4`,
-- `r = d = ν_e = 0`, `b = ν_b = 1` (`ρ = 4`, `θ*_nv = 3/4`, `b ρ - ν_b / θ*_nv = 8/3 > ν_e`,
-- `ψ*_o = 1/4`, `θ*_o = 1/2`) and the costs of `coexist_eradicating`, with `k = 0`,
-- `h_i = 7/2 > 0` and `h^o_v = -7/3 < 0`.
private theorem coexist_cooccurring : ∃ (P : Params) (C : Costs) (k : ℕ),
    (0 < P.lam ∧ 0 ≤ P.r ∧ 0 ≤ P.d ∧ P.d < P.b ∧ 0 < P.νb ∧ 0 ≤ P.νe ∧ 0 < C.cv2 ∧
      0 < C.cvBar) ∧ 1 < rho P ∧
    (∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x ∧
      fc 0 (x 0) (x 1) = 0) ∧
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = thetaO P ∧ x 1 = psiO P ∧ IsESSS P C k (fc β) x ∧
      fc β (x 0) (x 1) = 1 ∧ 0 < thetaO P := by
  set P : Params := ⟨4, 0, 1, 0, 1, 0⟩ with hP
  set C : Costs := ⟨0, 1, 10, 2, fun _ => 5, 1⟩ with hC
  have hρ : rho P = 4 := by norm_num [rho, hP]
  have hT : P.νe < threshold P := by norm_num [threshold, thetaNV, rho, hP]
  have hhi : 0 < hI P C 0 := by
    norm_num [hI, incentive, thetaNV, rho, infectionProb, avail,
      PrematureVaccineESS.sideEffectCost, toPrematureCosts, hP, hC]
  have hhvo : hVo P C 0 < 0 := by
    norm_num [hVo, incentive, thetaO, psiO, thetaNV, rho, infectionProb, avail,
      PrematureVaccineESS.sideEffectCost, toPrematureCosts, hP, hC]
  have hstd : 0 < P.lam ∧ 0 ≤ P.r ∧ 0 ≤ P.d ∧ P.d < P.b ∧ 0 < P.νb ∧ 0 ≤ P.νe ∧ 0 < C.cv2 ∧
      0 < C.cvBar := by norm_num [hP, hC]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hstd
  have hρ1 : 1 < rho P := by rw [hρ]; norm_num
  exact ⟨P, C, 0, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hρ1,
    exists_nonvaccinating h1 h2 h3 h4 h5 h6 h7 h8 0 hρ1 hhi,
    exists_cooccurring h1 h2 h3 h4 h5 h6 h7 h8 0 hρ1 hhvo hT⟩

/-! ### The theorem -/

/-- **Evolutionarily stable vaccination limits under dynamic vaccine availability.** Let the
rates satisfy `λ > 0`, `r, d ≥ 0`, `b > d`, `ν_b > 0` and `ν_e ≥ 0`, and the costs
`c_{v_2}, c̄_{v_2} > 0`. Write `ρ = λ / (r + b)`, `θ*_nv = 1 - 1 / ρ`, `ψ*_e` for the source's
`(-(b + ν_b - ν_e) + √((b + ν_b - ν_e)² + 4 ν_e ν_b)) / (2 ν_e)` if `ν_e > 0` and
`ν_b / (b + ν_b)` if `ν_e = 0`, `ψ*_o = ν_b / (b ρ - ν_e)`, `θ*_o = θ*_nv - ψ*_o`,
`T = b ρ - ν_b / θ*_nv`, and, when `k` influencers are vaccinated, `h` for the net cost of
vaccinating (`incentive`), `h_i = h(θ*_nv, 0)`, `h_v = h(0, ψ*_e)` and `h^o_v = h(θ*_o, ψ*_o)`.
ESSS (`IsESSS`) are taken among the follow-the-crowd responses `π(β) = min {β ψ, 1}` (`fc β`)
with `β ≥ 0`, and the limit of an ESSS is its state `x = (θ, ψ, η)`, with equilibrium response
`q* = π(β)(θ, ψ)`. For every `k`:

1. If `ρ ≤ 1` and `h(0, 0) > 0`, then `π(0)` is an ESSS with `q* = 0` and limit `(0, 0)`.

Assume now `ρ > 1`.

2. If `h_i > 0`, then `π(0)` is an ESSS with `q* = 0` and limit `(θ*_nv, 0)`.
3. If `h_v < 0` and `ν_e > T`, some `π(β)` is an ESSS with `q* = 1` and limit `(0, ψ*_e)`.
4. If `h^o_v < 0` and `ν_e < T`, some `π(β)` is an ESSS with `q* = 1` and limit
   `(θ*_o, ψ*_o)`.
5. If `ν_e ≠ T`, `h_i ≤ 0`, not both `h_v < 0` and `ν_e > T`, and not both `h^o_v < 0` and
   `ν_e < T`, then no `π(β)` is an ESSS.
6. There are never both an eradicating ESSS (limit with `θ = 0`) and a co-occurring ESSS
   (`q* = 1` and limit with `θ > 0`).
7. If `ν_e ≠ T`, complete eradication (`CompleteEradication`) holds iff `h_i ≤ 0`, `h_v < 0` and
   `ν_e > T`.
8. Assume `ν_e > T`, `c_i > 0`, `M ≥ 1`, `c_{v_1} < c_f(M)` and `c_f` monotone. Then `h_i` and
   `h_v` are antitone in `k`, and strictly antitone if `c_f` is strictly monotone;
   `h_i(M) < h_v(M) < 0`; and the least `k̄` with `h_v(k̄) < 0` and `h_i(k̄) ≤ 0` exists, is at
   most `M`, and complete eradication holds iff `k ≥ k̄`.

Finally, a non-vaccinating ESSS can coexist with either of the others:

9. There are rates and costs satisfying the conditions above, with `ρ > 1`, and a `k` for which
   `π(0)` is an ESSS with `q* = 0` and limit `(θ*_nv, 0)` and some `π(β)` is an ESSS with
   `q* = 1` and limit `(0, ψ*_e)`; and there are such rates, costs and `k` for which `π(0)` is an
   ESSS with `q* = 0` and limit `(θ*_nv, 0)` and some `π(β)` is an ESSS with `q* = 1` and limit
   `(θ*_o, ψ*_o)`, where `θ*_o > 0`.

Source: V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and
public", arXiv:2304.02380v2 (2023), Section 3: ODE (2), Lemmas 1 and 2 with Table 1 (the
attractors), Definition 1 (ESSS), Eqs. (4) and (6) (`h`, `h_i`, `h_v`, `h^o_v`), and Section 3.1:
Lemma 3 (items 1–5) with its proof in Appendix A, the remark after Lemma 3 that the eradicating
and co-occurring ESSS cannot coexist (item 6), Eq. (7) and the paragraph "Complete Eradication"
(item 7), and Theorem 1 with assumption A.1 and the remark that `c_f` increases (item 8), for the
follow-the-crowd responses `ϖ(ψ) = min {1, β ψ}` of Section 3.
Footnote 4 of Section 3.1 excludes `ν_e = T` (items 5 and 7). The sign conditions on the rates
and costs are implicit in the source. Item 9 makes precise the remark after Lemma 3 that multiple
ES-limits are possible. Not stated in the cited source: `h(0, 0) > 0` in item 1 (for `h(0, 0) < 0`
the best response at `(0, 0)` is `1`), the two readings of "increasing" in item 8 (monotone and
strictly monotone), `c_i > 0` and `M ≥ 1` there, and the parameters of item 9. -/
theorem esss_classification (P : Params) (C : Costs) (hlam : 0 < P.lam) (hr : 0 ≤ P.r)
    (hd : 0 ≤ P.d) (hbd : P.d < P.b) (hνb : 0 < P.νb) (hνe : 0 ≤ P.νe) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) :
    (∀ k, rho P ≤ 1 → 0 < incentive P C k 0 0 →
      ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x ∧ fc 0 (x 0) (x 1) = 0) ∧
    (1 < rho P →
      (∀ k, 0 < hI P C k → ∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧
        IsESSS P C k (fc 0) x ∧ fc 0 (x 0) (x 1) = 0) ∧
      (∀ k, hV P C k < 0 → threshold P < P.νe → ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = 0 ∧
        x 1 = psiE P ∧ IsESSS P C k (fc β) x ∧ fc β (x 0) (x 1) = 1) ∧
      (∀ k, hVo P C k < 0 → P.νe < threshold P → ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ,
        x 0 = thetaO P ∧ x 1 = psiO P ∧ IsESSS P C k (fc β) x ∧ fc β (x 0) (x 1) = 1) ∧
      (∀ k, P.νe ≠ threshold P → hI P C k ≤ 0 → ¬ (hV P C k < 0 ∧ threshold P < P.νe) →
        ¬ (hVo P C k < 0 ∧ P.νe < threshold P) → ∀ β, 0 ≤ β → ∀ x, ¬ IsESSS P C k (fc β) x) ∧
      (∀ k, ¬ ((∃ β, 0 ≤ β ∧ ∃ x, IsESSS P C k (fc β) x ∧ x 0 = 0) ∧
        ∃ β, 0 ≤ β ∧ ∃ x, IsESSS P C k (fc β) x ∧ fc β (x 0) (x 1) = 1 ∧ 0 < x 0)) ∧
      (∀ k, P.νe ≠ threshold P →
        (CompleteEradication P C k ↔ hI P C k ≤ 0 ∧ hV P C k < 0 ∧ threshold P < P.νe)) ∧
      (threshold P < P.νe → 0 < C.ci → 0 < C.M → C.cv1 < C.cf C.M → Monotone C.cf →
        Antitone (hI P C) ∧ Antitone (hV P C) ∧
        (StrictMono C.cf → StrictAnti (hI P C) ∧ StrictAnti (hV P C)) ∧
        hI P C C.M < hV P C C.M ∧ hV P C C.M < 0 ∧
        ∃ kbar, kbar ≤ C.M ∧ (hV P C kbar < 0 ∧ hI P C kbar ≤ 0) ∧
          (∀ k < kbar, ¬ (hV P C k < 0 ∧ hI P C k ≤ 0)) ∧
          ∀ k, CompleteEradication P C k ↔ kbar ≤ k)) ∧
    (∃ (P' : Params) (C' : Costs) (k : ℕ),
      (0 < P'.lam ∧ 0 ≤ P'.r ∧ 0 ≤ P'.d ∧ P'.d < P'.b ∧ 0 < P'.νb ∧ 0 ≤ P'.νe ∧ 0 < C'.cv2 ∧
        0 < C'.cvBar) ∧ 1 < rho P' ∧
      (∃ x : Fin 3 → ℝ, x 0 = thetaNV P' ∧ x 1 = 0 ∧ IsESSS P' C' k (fc 0) x ∧
        fc 0 (x 0) (x 1) = 0) ∧
      ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = psiE P' ∧ IsESSS P' C' k (fc β) x ∧
        fc β (x 0) (x 1) = 1) ∧
    (∃ (P' : Params) (C' : Costs) (k : ℕ),
      (0 < P'.lam ∧ 0 ≤ P'.r ∧ 0 ≤ P'.d ∧ P'.d < P'.b ∧ 0 < P'.νb ∧ 0 ≤ P'.νe ∧ 0 < C'.cv2 ∧
        0 < C'.cvBar) ∧ 1 < rho P' ∧
      (∃ x : Fin 3 → ℝ, x 0 = thetaNV P' ∧ x 1 = 0 ∧ IsESSS P' C' k (fc 0) x ∧
        fc 0 (x 0) (x 1) = 0) ∧
      ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = thetaO P' ∧ x 1 = psiO P' ∧ IsESSS P' C' k (fc β) x ∧
        fc β (x 0) (x 1) = 1 ∧ 0 < thetaO P') := by
  obtain ⟨hb, hρ, hρl⟩ := std_facts hlam hr hd hbd
  obtain ⟨-, hψEpos, hψE1⟩ := psiE_spec (P := P) hb hνb hνe
  refine ⟨fun k hρ1 hh => ⟨freeState (P := P) 0, rfl, psiEc_zero,
    isESSS_zero_free hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hh, by simp [response]⟩,
    fun hρ1 => ?_, coexist_eradicating, coexist_cooccurring⟩
  have hρinv0 : 0 < 1 / rho P := by positivity
  have hρinv : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
  have hθnv : 0 < thetaNV P := by simp only [thetaNV]; linarith
  -- items 2 and 3 as reusable facts
  have item2 : ∀ k, 0 < hI P C k → ∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧
      IsESSS P C k (fc 0) x ∧ fc 0 (x 0) (x 1) = 0 := fun k hhi =>
    exists_nonvaccinating hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hhi
  have item3 : ∀ k, hV P C k < 0 → threshold P < P.νe → ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ,
      x 0 = 0 ∧ x 1 = psiE P ∧ IsESSS P C k (fc β) x ∧ fc β (x 0) (x 1) = 1 := fun k hhv hT =>
    exists_eradicating hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hhv hT
  -- item 7 as a reusable fact
  have item7 : ∀ k, P.νe ≠ threshold P →
      (CompleteEradication P C k ↔ hI P C k ≤ 0 ∧ hV P C k < 0 ∧ threshold P < P.νe) := by
    intro k hT
    constructor
    · rintro ⟨hall, β, hβ, x, hx, hx0⟩
      have hhi : hI P C k ≤ 0 := by
        by_contra hpos
        push Not at hpos
        obtain ⟨y, hy0, -, hy, -⟩ := item2 k hpos
        have := hall 0 le_rfl y hy
        linarith
      rcases isESSS_cases hlam hr hd hbd hνb hνe hρ1 hβ hx with
        ⟨h0, -⟩ | ⟨-, -, hhv, hle, -⟩ | ⟨h0, -, hθ, -⟩
      · rw [hx0] at h0; linarith
      · exact ⟨hhi, hhv, lt_of_le_of_ne hle (Ne.symm hT)⟩
      · rw [hx0] at h0; linarith
    · rintro ⟨hhi, hhv, hT'⟩
      refine ⟨fun β hβ x hx => ?_, ?_⟩
      · rcases isESSS_cases hlam hr hd hbd hνb hνe hρ1 hβ hx with
          ⟨-, -, hpos, -⟩ | ⟨h0, -⟩ | ⟨-, -, -, -, hlt, -⟩
        · linarith
        · exact h0
        · linarith
      · obtain ⟨β, hβ, x, hx0, -, hx, -⟩ := item3 k hhv hT'
        exact ⟨β, hβ, x, hx, hx0⟩
  refine ⟨item2, item3, ?_, ?_, ?_, item7, ?_⟩
  · -- item 4
    intro k hhvo hT
    obtain ⟨β, hβ, x, hx0, hx1, hx, hq, -⟩ :=
      exists_cooccurring hlam hr hd hbd hνb hνe hcv2 hcvBar k hρ1 hhvo hT
    exact ⟨β, hβ, x, hx0, hx1, hx, hq⟩
  · -- item 5
    intro k hT hhi hnv hno β hβ x hx
    rcases isESSS_cases hlam hr hd hbd hνb hνe hρ1 hβ hx with
      ⟨-, -, hpos, -⟩ | ⟨-, -, hhv, hle, -⟩ | ⟨-, -, -, hhvo, hlt, -⟩
    · linarith
    · exact hnv ⟨hhv, lt_of_le_of_ne hle (Ne.symm hT)⟩
    · exact hno ⟨hhvo, hlt⟩
  · -- item 6
    rintro k ⟨⟨β, hβ, x, hx, hx0⟩, β', hβ', x', hx', hq', hx'0⟩
    have hle : threshold P ≤ P.νe := by
      rcases isESSS_cases hlam hr hd hbd hνb hνe hρ1 hβ hx with
        ⟨h0, -⟩ | ⟨-, -, -, hle, -⟩ | ⟨h0, -, hθ, -⟩
      · rw [hx0] at h0; linarith
      · exact hle
      · rw [hx0] at h0; linarith
    rcases isESSS_cases hlam hr hd hbd hνb hνe hρ1 hβ' hx' with
      ⟨-, -, -, hq0⟩ | ⟨h0, -⟩ | ⟨-, -, -, -, hlt, -⟩
    · rw [hq'] at hq0; norm_num at hq0
    · linarith
    · linarith
  · -- item 8
    intro hT hci hM hA1 hcf
    have hψE0 : 0 ≤ psiE P := hψEpos.le
    have hanti_i : Antitone (hI P C) := incentive_antitone hcv2 hcvBar le_rfl hcf
    have hanti_v : Antitone (hV P C) := incentive_antitone hcv2 hcvBar hψE0 hcf
    have hMne : (C.M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have hvM : hV P C C.M = C.cv1 - C.cf C.M := by
      simp [hV, incentive, infectionProb, hMne]
    have hip : 0 < infectionProb P (thetaNV P) 0 := by
      unfold infectionProb avail
      have : 0 < P.lam * thetaNV P := mul_pos hlam hθnv
      apply div_pos this; simp only [mul_zero, add_zero]; linarith
    have hiM : hI P C C.M = C.cv1 - infectionProb P (thetaNV P) 0 * C.ci - C.cf C.M := by
      simp [hI, incentive, hMne]
    have hvneg : hV P C C.M < 0 := by rw [hvM]; linarith
    have hivM : hI P C C.M < hV P C C.M := by
      rw [hiM, hvM]; have := mul_pos hip hci; linarith
    classical
    have hex : ∃ k, hV P C k < 0 ∧ hI P C k ≤ 0 := ⟨C.M, hvneg, by linarith⟩
    refine ⟨hanti_i, hanti_v, fun hs => ⟨incentive_strictAnti hcv2 hcvBar le_rfl hs,
      incentive_strictAnti hcv2 hcvBar hψE0 hs⟩, hivM, hvneg, Nat.find hex,
      Nat.find_min' hex ⟨hvneg, by linarith⟩, Nat.find_spec hex,
      fun k hk => Nat.find_min hex hk, fun k => ?_⟩
    rw [item7 k (ne_of_gt hT)]
    constructor
    · rintro ⟨hhi, hhv, -⟩
      exact Nat.find_min' hex ⟨hhv, hhi⟩
    · intro hk
      obtain ⟨hv, hi⟩ := Nat.find_spec hex
      exact ⟨(hanti_i hk).trans hi, lt_of_le_of_lt (hanti_v hk) hv, hT⟩

end Domains.Biology.Epidemiology.DynamicVaccineSupplyESS
