/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Healthy state and endemic equilibria of a networked SEIRS epidemic with travel flows

Sub-populations of constant sizes are connected by travel and each runs an SEIRS epidemic
locally. This module fixes that model — its parameters, its flow matrix, its standing
assumptions, its state matrix and vector field, its healthy state, the reduced system in the
exposed, infected and recovered proportions, the block of the Jacobian that decides the
stability of the healthy state, and the notion of an endemic equilibrium — and states, as a
target, the invariance of the proportions, the stability dichotomy for the healthy state, the
failure of the source's sufficient condition for an endemic equilibrium, and the uniqueness of
an endemic equilibrium.

## References

* B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows in a
  networked SEIRS epidemic process", arXiv:2309.11588 (2023), Sections 3 and 4,
  <https://doi.org/10.48550/arXiv.2309.11588>. Published version: IEEE Transactions on Network
  Science and Engineering 11 (2024), 6664–6677, <https://doi.org/10.1109/tnse.2024.3468991>.
-/


@[expose] public section

namespace WantedExt.Biology.Epidemiology.NetworkedSEIRSFlowsWanted

open Matrix MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data of a networked SEIRS epidemic with travel flows on the sub-populations `ι`:
`size i` is the constant size `N i` of sub-population `i`, `immunityLoss i`, `infection i`,
`incubation i` and `healing i` are its rates `α i`, `β i`, `σ i` and `δ i` of immunity loss,
infection, progression from exposed to infectious and recovery, `outflow i` is the fraction
`γ i` of sub-population `i` that travels out per unit time, and `share i j` is the share
`w i j` of the individuals leaving sub-population `j` that arrive at sub-population `i`.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, Eqs. (1)–(4). -/
structure Params (ι : Type*) where
  /-- The constant size `N i` of sub-population `i`. -/
  size : ι → ℝ
  /-- The rate `α i` at which recovered individuals of sub-population `i` lose immunity. -/
  immunityLoss : ι → ℝ
  /-- The infection rate `β i` of sub-population `i`. -/
  infection : ι → ℝ
  /-- The rate `σ i` at which exposed individuals of sub-population `i` become infectious. -/
  incubation : ι → ℝ
  /-- The healing rate `δ i` of sub-population `i`. -/
  healing : ι → ℝ
  /-- The fraction `γ i` of sub-population `i` that travels out per unit time. -/
  outflow : ι → ℝ
  /-- The share `w i j` of the individuals leaving sub-population `j` that arrive at `i`. -/
  share : ι → ι → ℝ

/-- The flow matrix `Φ = N⁻¹ W Γ N` of the networked SEIRS model: its entry
`Φ i j = (N j / N i) * w i j * γ j` is the number of individuals arriving at sub-population `i`
from sub-population `j` per unit time, per individual of sub-population `i`.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, Eq. (4) and the display
before it. -/
noncomputable def flow (p : Params ι) : Matrix ι ι ℝ :=
  fun i j => p.size j / p.size i * p.share i j * p.outflow j

/-- The standing assumptions on a networked SEIRS model with travel flows: the rates `α i`,
`β i`, `σ i`, `δ i` are positive (Assumption 2); the sub-population sizes are positive and the
travel fractions `γ i` nonnegative; the travel shares are nonnegative, a sub-population sends
none of its travelers to itself, and the shares of the travelers leaving a sub-population that
does travel sum to one, which is how the source defines them, as a quotient by the total flow
out of that sub-population, leaving them unconstrained where that flow is zero; and the total
inflow of each sub-population equals its total outflow (Assumption 1), written here, as the
source writes it, as `γ i = ∑ j, Φ i j`.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, the definitions of `γ j`
and `w i j` after Eq. (3), Assumptions 1 and 2, and the proof of Proposition 3 (the reading
`γ i = ∑ j, Φ i j` of Assumption 1). -/
def Admissible (p : Params ι) : Prop :=
  (∀ i, 0 < p.size i) ∧ (∀ i, 0 < p.immunityLoss i) ∧ (∀ i, 0 < p.infection i) ∧
  (∀ i, 0 < p.incubation i) ∧ (∀ i, 0 < p.healing i) ∧ (∀ i, 0 ≤ p.outflow i) ∧
  (∀ i j, 0 ≤ p.share i j) ∧ (∀ i, p.share i i = 0) ∧
  (∀ j, 0 < p.outflow j → ∑ i, p.share i j = 1) ∧
  (∀ i, ∑ j, flow p i j = p.outflow i)

/-- The local transition rate from compartment `c` to compartment `d` at sub-population `i`,
when the infected proportion there is `xi`: susceptible to exposed at rate `β i * xi`, exposed
to infected at rate `σ i`, infected to recovered at rate `δ i`, and recovered to susceptible at
rate `α i`; every other pair of compartments has rate `0`. Compartments are coded `0`
susceptible, `1` exposed, `2` infected and `3` recovered.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, Eq. (4). -/
def localRate (p : Params ι) (i : ι) (xi : ℝ) (c d : Fin 4) : ℝ :=
  if c = 0 ∧ d = 1 then p.infection i * xi
  else if c = 1 ∧ d = 2 then p.incubation i
  else if c = 2 ∧ d = 3 then p.healing i
  else if c = 3 ∧ d = 0 then p.immunityLoss i
  else 0

/-- The state matrix `H(z) = -Q(z) + M(z)` of the networked SEIRS model at the state `z`, whose
coordinate `(c, i)` is the proportion of sub-population `i` in compartment `c` (`0`
susceptible, `1` exposed, `2` infected, `3` recovered). Its entry in row `(c, i)` and column
`(d, j)` is `Φ i j` when `c = d`, plus, when `i = j`, the local rate from `d` to `c` at `i`
minus, when also `c = d`, the sub-population's travel fraction `γ i` together with the total
local rate out of `c`. The infected proportions `z (2, i)` enter through the rate
`β i * z (2, i)` from susceptible to exposed, so the matrix depends on the state.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, Eqs. (7)–(10). -/
noncomputable def stateMatrix (p : Params ι) (z : Fin 4 × ι → ℝ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ := fun a b =>
  (if a.1 = b.1 then flow p a.2 b.2 else 0) +
    if a.2 = b.2 then
      localRate p a.2 (z (2, a.2)) b.1 a.1 -
        (if a.1 = b.1 then p.outflow a.2 + ∑ d, localRate p a.2 (z (2, a.2)) a.1 d else 0)
    else 0

/-- The vector field `ż = H(z) z` of the networked SEIRS model with travel flows, on the states
`z` whose coordinate `(c, i)` is the proportion of sub-population `i` in compartment `c` (`0`
susceptible, `1` exposed, `2` infected, `3` recovered). Written out, it is
`ṡ i = α i * r i - (β i * x i + γ i) * s i + ∑ j, Φ i j * s j`,
`ė i = β i * x i * s i - (σ i + γ i) * e i + ∑ j, Φ i j * e j`,
`ẋ i = σ i * e i - (δ i + γ i) * x i + ∑ j, Φ i j * x j` and
`ṙ i = δ i * x i - (α i + γ i) * r i + ∑ j, Φ i j * r j`.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 3, Eqs. (4), (6) and (12). -/
noncomputable def field (p : Params ι) (z : Fin 4 × ι → ℝ) : Fin 4 × ι → ℝ :=
  stateMatrix p z *ᵥ z

/-- The healthy state `(s, e, x, r) = (1, 0, 0, 0)`: every sub-population is wholly
susceptible.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 4.1, Proposition 2. -/
def healthy (ι : Type*) : Fin 4 × ι → ℝ := fun a => if a.1 = 0 then 1 else 0

/-- The vector field of the networked SEIRS model in the exposed, infected and recovered
proportions alone, obtained from the full system by substituting `s i = 1 - e i - x i - r i`;
the coordinate `(c, i)` carries compartment `c` of sub-population `i`, coded `0` exposed, `1`
infected and `2` recovered. Written out, it is
`ė i = β i * (1 - e i - x i - r i) * x i - (σ i + γ i) * e i + ∑ j, Φ i j * e j`,
`ẋ i = σ i * e i - (δ i + γ i) * x i + ∑ j, Φ i j * x j` and
`ṙ i = δ i * x i - (α i + γ i) * r i + ∑ j, Φ i j * r j`. Its healthy state is the origin.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 4.1, Eq. (13). -/
noncomputable def reducedField (p : Params ι) (y : Fin 3 × ι → ℝ) : Fin 3 × ι → ℝ := fun a =>
  (∑ j, flow p a.2 j * y (a.1, j)) - p.outflow a.2 * y a +
    if a.1 = 0 then
      p.infection a.2 * (1 - y (0, a.2) - y (1, a.2) - y (2, a.2)) * y (1, a.2) -
        p.incubation a.2 * y (0, a.2)
    else if a.1 = 1 then p.incubation a.2 * y (0, a.2) - p.healing a.2 * y (1, a.2)
    else p.healing a.2 * y (1, a.2) - p.immunityLoss a.2 * y (2, a.2)

/-- The matrix `U` of the networked SEIRS model: the block of the Jacobian of the reduced
system at the healthy state that carries the exposed (`0`) and infected (`1`) coordinates,
namely `U = [[-Σ - Γ + Φ, B], [Σ, -D - Γ + Φ]]` with `B = diag(β i)`, `Σ = diag(σ i)`,
`D = diag(δ i)` and `Γ = diag(γ i)`. The Jacobian at the healthy state is block lower
triangular with `U` and `-A - Γ + Φ` on its diagonal, so the stability of the healthy state is
decided by `U`.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 4.1, Eqs. (14)–(16). -/
noncomputable def jacobianBlock (p : Params ι) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ := fun a b =>
  (if a.1 = b.1 then flow p a.2 b.2 else 0) +
    if a.2 = b.2 then
      if a.1 = 0 then
        if b.1 = 0 then -(p.incubation a.2 + p.outflow a.2) else p.infection a.2
      else if b.1 = 0 then p.incubation a.2 else -(p.healing a.2 + p.outflow a.2)
    else 0

/-- An endemic equilibrium of the networked SEIRS model: a state at which the vector field
vanishes, whose four proportions sum to one at every sub-population and all of whose
coordinates are positive.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process" (arXiv:2309.11588), Section 4.2, Theorems 2 and 3
(an equilibrium `z* ≫ 0` of Eq. (4)). -/
def IsEndemicEquilibrium (p : Params ι) (z : Fin 4 × ι → ℝ) : Prop :=
  (∀ a, 0 < z a) ∧ (∀ i, ∑ c, z (c, i) = 1) ∧ field p z = 0

/-- **Healthy-state stability and endemic equilibria of networked SEIRS with travel flows.**
Sub-populations of constant sizes `N i` are connected by travel, a fraction `γ i` of
sub-population `i` leaving per unit time and a share `w i j` of the travelers leaving `j`
arriving at `i`, with total inflow equal to total outflow at every sub-population; locally each
sub-population runs an SEIRS model with positive rates `β i`, `σ i`, `δ i`, `α i`, giving the
system `field` for the proportions `(s, e, x, r)`. Under those assumptions:

* every forward solution of `field` that starts with nonnegative proportions summing to one at
  each sub-population keeps its proportions in `[0, 1]` and summing to one at every time
  `t ≥ 0`, and the healthy state `(1, 0, 0, 0)` is an equilibrium;
* if `U` is Hurwitz, every eigenvalue having negative real part, that is `s(U) < 0`, the
  healthy state of the reduced system `reducedField` in `(e, x, r)` is locally exponentially
  stable, and if some eigenvalue has positive real part, that is `s(U) > 0`, it is unstable,
  meaning not Lyapunov stable. The spectrum of a square matrix over a nonempty finite index
  type is finite and nonempty, so these two conditions are `s(U) < 0` and `s(U) > 0` for the
  spectral abscissa `s`, the largest real part of an eigenvalue;
* the vector that weighs each coordinate `(c, i)` by `N i` is a left null vector of the state
  matrix `H(z)` at every state `z`, and at every state with nonnegative infected proportions
  `s(H(z)) = 0`, so the hypothesis `inf_{t ≥ t₀} s(H(t)) > 0` of the source's Theorem 2 holds
  for no state of this model and the theorem yields no endemic equilibrium here. Theorem 2 is
  therefore not stated as a target;
* if `γ i ≤ β i` for every sub-population, an endemic equilibrium, a positive equilibrium whose
  proportions sum to one at each sub-population, is unique when one exists.

Stability is that of Khalil's definitions, relative to forward solutions defined for all
`t ≥ 0`. The source states local exponential stability and instability for the full system (6)
and proves both from the Jacobian (16) of the reduced system (13), which is the system stated
here: the healthy state is not exponentially stable in the full state space, where the states
`(1 + c) · (1, 0, 0, 0)` are equilibria for every `c`. The travel shares of a sub-population are
required to sum to one only where that sub-population travels, since the source defines them by
dividing by its total outflow; a lone sub-population, which Assumption 1 then leaves with no
outflow, is the classical SEIRS model. The condition `γ i ≤ β i` is the
source's sufficient condition for uniqueness; the source's Remark 1 says that it is not
necessary for an endemic equilibrium to exist.

Source: B. A. Butler, R. Stern and P. E. Paré, "Analysis and applications of population flows
in a networked SEIRS epidemic process", arXiv:2309.11588 (2023), Section 3 (Assumptions 1–2,
Lemma 5) and Section 4 (Propositions 2–3, Corollary 1, Theorems 2–3),
https://doi.org/10.48550/arXiv.2309.11588. Published version: IEEE Transactions on Network
Science and Engineering 11 (2024), 6664–6677, https://doi.org/10.1109/tnse.2024.3468991. The
source does not prove that the hypothesis of its Theorem 2 fails for this model; that
consequence of the travel shares summing to one is derived here. -/
public theorem_wanted networkedSEIRS_healthyState_and_endemicEquilibria
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : Params ι) (hp : Admissible p) :
    (∀ z : ℝ → (Fin 4 × ι → ℝ), IsForwardSolution (field p) z → (∀ a, 0 ≤ z 0 a) →
        (∀ i, ∑ c, z 0 (c, i) = 1) → ∀ t, 0 ≤ t →
        (∀ a, z t a ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i, ∑ c, z t (c, i) = 1) ∧
      field p (healthy ι) = 0 ∧
      ((jacobianBlock p).IsHurwitz → IsLocallyExponentiallyStable (reducedField p) 0) ∧
      ((∃ μ ∈ spectrum ℂ ((jacobianBlock p).map (algebraMap ℝ ℂ)), 0 < μ.re) →
        ¬ IsLyapunovStable (reducedField p) 0) ∧
      (∀ z : Fin 4 × ι → ℝ, (fun a : Fin 4 × ι => p.size a.2) ᵥ* stateMatrix p z = 0) ∧
      (∀ z : Fin 4 × ι → ℝ, (∀ i, 0 ≤ z (2, i)) →
        (0 : ℂ) ∈ spectrum ℂ ((stateMatrix p z).map (algebraMap ℝ ℂ)) ∧
          ∀ μ ∈ spectrum ℂ ((stateMatrix p z).map (algebraMap ℝ ℂ)), μ.re ≤ 0) ∧
      ((∀ i, p.outflow i ≤ p.infection i) → ∀ z y : Fin 4 × ι → ℝ,
        IsEndemicEquilibrium p z → IsEndemicEquilibrium p y → z = y)

end WantedExt.Biology.Epidemiology.NetworkedSEIRSFlowsWanted
