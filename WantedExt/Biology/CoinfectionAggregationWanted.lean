/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace WantedExt.Biology.CoinfectionAggregationWanted

open Filter
open scoped Topology

/-- Parameters of the primary–opportunistic coinfection model; competition indices
`0`, `1`, `2` denote `S`, `U`, `V`, respectively. -/
structure Parameters where
  r : ℝ
  m : ℝ
  aU : ℝ
  aV : ℝ
  βU : ℝ
  βV : ℝ
  γ : ℝ
  μU : ℝ
  μV : ℝ
  transmission : ℝ
  δ : ℝ
  c : Matrix (Fin 3) (Fin 3) ℝ

/-- The limiting fraction of primary-infected hosts that are coinfected. -/
noncomputable def fastFraction (p : Parameters) : ℝ :=
  if p.transmission ≤ p.δ then 0 else 1 - p.δ / p.transmission

/-- The demographic and primary-infection terms in compartment order `(S, U, V)`. -/
def slowField (p : Parameters) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let S := x 0
  let U := x 1
  let V := x 2
  ![p.r * S + p.aU * p.r * U + p.aV * p.r * V - p.m * S -
      (p.c 0 0 * S + p.c 0 1 * U + p.c 0 2 * V) * S -
      p.βU * S * U - p.βV * S * V + p.γ * U,
    -p.m * U - (p.c 1 0 * S + p.c 1 1 * U + p.c 1 2 * V) * U +
      p.βU * S * U + p.βV * S * V - p.γ * U - p.μU * U,
    -p.m * V - (p.c 2 0 * S + p.c 2 1 * U + p.c 2 2 * V) * V - p.μV * V]

/-- The full vector field on fast time `τ`; its biological domain has `U + V > 0`. -/
noncomputable def fullField (p : Parameters) (ε : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let g := slowField p x
  let f := p.transmission * x 1 * x 2 / (x 1 + x 2) - p.δ * x 2
  ![ε * g 0, -f + ε * g 1, f + ε * g 2]

/-- The seven coefficients of the demographic primary-disease SIS reduction. -/
structure AveragedCoefficients where
  a : ℝ
  cSI : ℝ
  cIS : ℝ
  cII : ℝ
  β : ℝ
  γ : ℝ
  μ : ℝ

/-- Averaging over primary-only and coinfected hosts at the fast equilibrium. -/
noncomputable def averagedCoefficients (p : Parameters) : AveragedCoefficients :=
  let ν := fastFraction p
  { a := (1 - ν) * p.aU + ν * p.aV
    cSI := (1 - ν) * p.c 0 1 + ν * p.c 0 2
    cIS := (1 - ν) * p.c 1 0 + ν * p.c 2 0
    cII := (1 - ν) ^ 2 * p.c 1 1 +
      (1 - ν) * ν * (p.c 1 2 + p.c 2 1) + ν ^ 2 * p.c 2 2
    β := (1 - ν) * p.βU + ν * p.βV
    γ := (1 - ν) * p.γ
    μ := (1 - ν) * p.μU + ν * p.μV }

/-- The aggregated demographic SIS equations for `(S, I)` on slow time `t = ετ`. -/
noncomputable def reducedField (p : Parameters) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let q := averagedCoefficients p
  let S := x 0
  let I := x 1
  ![p.r * S + q.a * p.r * I - p.m * S -
      (p.c 0 0 * S + q.cSI * I) * S - q.β * S * I + q.γ * I,
    -p.m * I - (q.cIS * S + q.cII * I) * I +
      q.β * S * I - q.γ * I - q.μ * I]

/-- The total primary-infected population is `I = U + V`. -/
def aggregate (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1 + x 2]

/-- Lifting `(S, I)` to the attracting fast equilibrium. -/
noncomputable def liftState (p : Parameters) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0, (1 - fastFraction p) * x 1, fastFraction p * x 1]

/-- Local asymptotic stability for an autonomous field: equilibrium, global forward
existence from a neighborhood, Lyapunov stability of every forward solution, and attraction
of every forward solution from a neighborhood. -/
def IsAsymptoticallyStable (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (e : Fin n → ℝ) : Prop :=
  f e = 0 ∧
  (∃ ρ > 0, ∀ y : Fin n → ℝ, dist y e < ρ →
    ∃ z : ℝ → Fin n → ℝ, z 0 = y ∧
      ∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) ∧
  (∀ η > 0, ∃ ρ > 0, ∀ z : ℝ → Fin n → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) → dist (z 0) e < ρ →
      ∀ t, 0 ≤ t → dist (z t) e < η) ∧
  (∃ ρ > 0, ∀ z : ℝ → Fin n → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt z (f (z t)) t) → dist (z 0) e < ρ →
      Tendsto z atTop (𝓝 e))

/-- Approximate aggregation of the primary–opportunistic coinfection model of Marvá,
Venturino and Bravo de la Parra, *A time scales approach to coinfection by opportunistic
diseases*, arXiv:1403.3517 (2014), Section 2,
https://doi.org/10.48550/arXiv.1403.3517; published in Journal of Applied Mathematics 2015,
https://doi.org/10.1155/2015/275485.

The fast subsystem is the existing closed-population `SIS.IsSolution` with transmission
`λ`, recovery `δ`, and population `I`. Positive initial coinfection tends to `ν* I`,
including the threshold `λ = δ`. Summing the full equations eliminates the fast transfers;
substitution at the fast equilibrium gives all seven averaged coefficients and the
same demographic SIS form on `t = ετ`.

Every nonnegative reduced equilibrium with positive infected population and a Hurwitz
Jacobian lifts to nearby nonnegative asymptotically stable full equilibria for sufficiently
small positive `ε`. The positive-population restriction makes frequency-dependent
transmission well-defined; the rate signs and fertility ordering specify the biological
parameter domain. The Hurwitz condition expresses hyperbolic asymptotic stability for the
polynomial reduced field. Nearness is quantified for every positive tolerance, and stability
includes forward solution existence. -/
theorem_wanted approximate_aggregation (p : Parameters)
    (hr : 0 < p.r) (hm : 0 < p.m)
    (haV : 0 < p.aV) (haVU : p.aV < p.aU) (haU : p.aU < 1)
    (htransmission : 0 ≤ p.transmission) (hδ : 0 < p.δ)
    (hβU : 0 ≤ p.βU) (hβV : 0 ≤ p.βV) (hγ : 0 ≤ p.γ)
    (hμU : 0 ≤ p.μU) (hμV : 0 ≤ p.μV) (hc : ∀ i j, 0 ≤ p.c i j) :
    (∀ (I : ℝ) (U V : ℝ → ℝ), 0 < I →
      MathlibExt.Biology.Epidemiology.SIS.IsSolution p.transmission p.δ I U V →
      U 0 + V 0 = I → 0 ≤ U 0 → 0 < V 0 →
      (∀ τ, 0 ≤ τ → U τ + V τ = I ∧
        HasDerivAt V (p.transmission * (I - V τ) * V τ / I - p.δ * V τ) τ) ∧
      Tendsto V atTop (𝓝 (fastFraction p * I))) ∧
    (∀ (ε : ℝ) (x : Fin 3 → ℝ),
      aggregate (fullField p ε x) = ε • aggregate (slowField p x)) ∧
    (∀ (ε : ℝ) (z : ℝ → Fin 3 → ℝ), 0 < ε →
      (∀ τ, 0 ≤ τ → HasDerivAt z (fullField p ε (z τ)) τ) →
      ∀ t, 0 ≤ t → HasDerivAt (fun s => aggregate (z (s / ε)))
        (aggregate (slowField p (z (t / ε)))) t) ∧
    (∀ x : Fin 2 → ℝ, 0 < x 1 →
      fullField p 0 (liftState p x) = 0 ∧
      aggregate (slowField p (liftState p x)) = reducedField p x) ∧
    (∀ (e : Fin 2 → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e 0 → 0 < e 1 → reducedField p e = 0 →
      HasFDerivAt (reducedField p)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) e →
      A.IsHurwitz →
      ∀ η > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ E : Fin 3 → ℝ, (∀ i, 0 ≤ E i) ∧ 0 < E 1 + E 2 ∧
          dist E (liftState p e) < η ∧ IsAsymptoticallyStable 3 (fullField p ε) E)

end WantedExt.Biology.CoinfectionAggregationWanted
