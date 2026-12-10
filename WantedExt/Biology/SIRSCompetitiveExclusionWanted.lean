/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Convex.Segment

/-!
# Competitive exclusion in a two-variant SIRS model

The shared immune class permits coexistence only when the variant reproduction numbers agree.
-/

@[expose] public section

namespace WantedExt.Biology.SIRSCompetitiveExclusionWanted

open Filter
open scoped Topology

/-- Parameters of the two-variant SIRS model: the recruitment rate $\Lambda$ (`lambda`), the
death rates $d_S$, $d_{I_i}$ and $d_R$ (`dS`, `dI i`, `dR`), the transmission rates $\beta_i$
(`beta i`), recovery rates $\gamma_i$ (`gamma i`), detection rates $\rho_i$ (`rho i`) and the
waning rate $\delta$ (`delta`), for the variants $i = 1, 2$. The two variants are indexed by
`Fin 2`, with index `0` representing variant 1. The structure imposes no sign constraints. -/
structure Params where
  lambda : ℝ
  dS : ℝ
  dI : Fin 2 → ℝ
  dR : ℝ
  beta : Fin 2 → ℝ
  gamma : Fin 2 → ℝ
  rho : Fin 2 → ℝ
  delta : ℝ

/-- Coordinates `0`, `1`, `2`, `3` are respectively `S`, `I₁`, `I₂`, `R`. -/
abbrev State := Fin 4 → ℝ

/-- The nonnegative feasible region. -/
def stateSpace : Set State := {x | ∀ k, 0 ≤ x k}

/-- Total removal rate from infection with variant `i`. -/
noncomputable def removal (p : Params) (i : Fin 2) : ℝ :=
  p.gamma i + p.rho i + p.dI i

/-- The two-variant SIRS vector field, with one shared immune class and no co-infection: in
the notation of `Params`, at the state $(S, I_1, I_2, R)$ it is
$S' = \Lambda - \beta_1 S I_1 - \beta_2 S I_2 - d_S S + \delta R$,
$I_i' = \beta_i S I_i - (\gamma_i + \rho_i + d_{I_i}) I_i$ for $i = 1, 2$, and
$R' = (\gamma_1 + \rho_1) I_1 + (\gamma_2 + \rho_2) I_2 - (d_R + \delta) R$. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.lambda - p.beta 0 * x 0 * x 1 - p.beta 1 * x 0 * x 2 - p.dS * x 0 + p.delta * x 3,
    p.beta 0 * x 0 * x 1 - removal p 0 * x 1,
    p.beta 1 * x 0 * x 2 - removal p 1 * x 2,
    (p.gamma 0 + p.rho 0) * x 1 + (p.gamma 1 + p.rho 1) * x 2 -
      (p.dR + p.delta) * x 3]

/-- The variant-specific reproduction number
$R_{0i} = \frac{\beta_i}{\gamma_i + \rho_i + d_{I_i}} \cdot \frac{\Lambda}{d_S}$, in the notation
of `Params`. -/
noncomputable def reproductionNumber (p : Params) (i : Fin 2) : ℝ :=
  p.beta i / removal p i * (p.lambda / p.dS)

/-- New-infection Jacobian on the two infected compartments at the disease-free state. -/
noncomputable def infectionMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => p.beta i * (p.lambda / p.dS))

/-- Removal Jacobian on the two infected compartments. -/
noncomputable def removalMatrix (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (removal p)

/-- The existing next-generation-matrix reproduction number for the concrete model. -/
noncomputable def R0 (p : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (infectionMatrix p) (removalMatrix p)

/-- The disease-free equilibrium $(S, I_1, I_2, R) = (\Lambda / d_S, 0, 0, 0)$. -/
noncomputable def diseaseFree (p : Params) : State := ![p.lambda / p.dS, 0, 0, 0]

/-- The single-variant equilibrium, including its algebraic continuation below threshold. -/
noncomputable def endemic (p : Params) (i : Fin 2) : State :=
  let S := removal p i / p.beta i
  let I := (p.lambda - p.dS * S) /
    (removal p i - p.delta * (p.gamma i + p.rho i) / (p.dR + p.delta))
  ![S, if i = 0 then I else 0, if i = 1 then I else 0,
    (p.gamma i + p.rho i) * I / (p.dR + p.delta)]

/-- A forward integral curve; at time zero the derivative is taken within `[0, ∞)`. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0)

/-- Lyapunov stability relative to feasible initial states. -/
def IsLyapunovStable (p : Params) (e : State) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
    dist (x 0) e < r → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- A feasible equilibrium that is Lyapunov stable and attracts all sufficiently close
feasible initial states. Forward solution existence is stated separately below. -/
def IsAsymptoticallyStable (p : Params) (e : State) : Prop :=
  e ∈ stateSpace ∧ field p e = 0 ∧ IsLyapunovStable p e ∧
    ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      dist (x 0) e < r → Tendsto x atTop (𝓝 e)

/-- Arbitrarily close strictly interior initial states have trajectories escaping a fixed
neighborhood of the equilibrium. -/
def IsUnstableTowardInterior (p : Params) (e : State) : Prop :=
  ∃ ε > 0, ∀ r > 0, ∃ (x : ℝ → State) (t : ℝ),
    IsSolution p x ∧ (∀ k, 0 < x 0 k) ∧ dist (x 0) e < r ∧
      0 ≤ t ∧ ε ≤ dist (x t) e

/-- Each base point in `B` is Lyapunov stable, and every sufficiently close feasible trajectory
converges to a point of the limit set `K`. Attraction is transverse: the limit need not be the
base point around which the initial neighborhood was taken. -/
def IsTransversallyAsymptoticallyStable (p : Params) (B K : Set State) : Prop :=
  ∀ e ∈ B, IsLyapunovStable p e ∧
    ∃ r > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      dist (x 0) e < r → ∃ q ∈ K, Tendsto x atTop (𝓝 q)

/-- **Competitive exclusion in the two-variant SIRS model.** With positive recruitment,
natural removal and transmission rates and nonnegative recovery, isolation and waning rates,
the nonnegative orthant is positively invariant and has unique forward solutions. The concrete
next-generation reproduction number equals the maximum of the two variant numbers. Each
single-variant equilibrium is feasible exactly at or above its own threshold and coincides
with the disease-free equilibrium at threshold.

Below the maximum threshold the disease-free equilibrium is the only feasible equilibrium
and is locally asymptotically stable; above it the disease-free equilibrium is unstable.
For either ordering of the variants, if the larger reproduction number exceeds one and the
smaller is below one, only the dominant endemic equilibrium is feasible and it is locally
asymptotically stable. If both exceed one, both endemic equilibria are feasible, the dominant
one is locally asymptotically stable, and the other is unstable toward interior initial states.
If the two numbers are equal and exceed one, the endemic endpoints span an equilibrium segment
whose open segment has both infections positive. Trajectories on the closed segment are
stationary (neutral tangential behavior); each open-segment point is Lyapunov stable and
attracts nearby feasible trajectories to a point of the closed segment. Transversal stability
is asserted only at open-segment base points. Any feasible equilibrium with both infections
positive requires equal variant reproduction numbers. The immune coordinate may be zero when
recovery and isolation vanish. No stability claim is made at a reproduction number equal to one.

Source: A. S. Ciupeanu, M. Varughese, W. C. Roda, D. Han, Q. Cheng and M. Y. Li,
"Mathematical modeling of the dynamics of COVID-19 variants of concern: asymptotic and
finite-time perspectives", Infectious Disease Modelling 7(4) (2022), 581–596, model (1),
Equations 3–6 and Theorem 1, https://doi.org/10.1016/j.idm.2022.08.004, PMCID PMC9454204.
Related source: V. Andreasen, J. Lin and S. A. Levin, "The dynamics of cocirculating influenza
strains conferring partial cross-immunity", Journal of Mathematical Biology 35 (1997), 825–842,
https://doi.org/10.1007/s002850050079. -/
theorem_wanted competitive_exclusion (p : Params)
    (hLambda : 0 < p.lambda) (hDS : 0 < p.dS) (hDI : ∀ i, 0 < p.dI i)
    (hDR : 0 < p.dR) (hBeta : ∀ i, 0 < p.beta i)
    (hGamma : ∀ i, 0 ≤ p.gamma i) (hRho : ∀ i, 0 ≤ p.rho i) (hDelta : 0 ≤ p.delta) :
    (∀ x₀ ∈ stateSpace, ∃ x : ℝ → State, x 0 = x₀ ∧ IsSolution p x ∧
      ∀ y : ℝ → State, IsSolution p y → y 0 = x₀ → Set.EqOn y x (Set.Ici 0)) ∧
    (∀ x : ℝ → State, IsSolution p x → x 0 ∈ stateSpace →
      ∀ t, 0 ≤ t → x t ∈ stateSpace) ∧
    R0 p = max (reproductionNumber p 0) (reproductionNumber p 1) ∧
    (diseaseFree p ∈ stateSpace ∧ field p (diseaseFree p) = 0) ∧
    (∀ i, field p (endemic p i) = 0 ∧
      (endemic p i ∈ stateSpace ↔ 1 ≤ reproductionNumber p i) ∧
      (reproductionNumber p i = 1 → endemic p i = diseaseFree p)) ∧
    (R0 p < 1 → IsAsymptoticallyStable p (diseaseFree p) ∧
      ∀ e ∈ stateSpace, field p e = 0 → e = diseaseFree p) ∧
    (1 < R0 p → ¬ IsLyapunovStable p (diseaseFree p)) ∧
    (∀ i j : Fin 2, i ≠ j → reproductionNumber p j < 1 →
      1 < reproductionNumber p i →
        IsAsymptoticallyStable p (endemic p i) ∧ endemic p j ∉ stateSpace) ∧
    (∀ i j : Fin 2, i ≠ j → 1 < reproductionNumber p j →
      reproductionNumber p j < reproductionNumber p i →
        endemic p i ∈ stateSpace ∧ endemic p j ∈ stateSpace ∧
          IsAsymptoticallyStable p (endemic p i) ∧
          IsUnstableTowardInterior p (endemic p j)) ∧
    (reproductionNumber p 0 = reproductionNumber p 1 → 1 < reproductionNumber p 0 →
      let K := segment ℝ (endemic p 0) (endemic p 1)
      endemic p 0 ≠ endemic p 1 ∧
        (∀ e ∈ K, e ∈ stateSpace ∧ field p e = 0) ∧
        (∀ e ∈ openSegment ℝ (endemic p 0) (endemic p 1), 0 < e 1 ∧ 0 < e 2) ∧
        (∀ x : ℝ → State, IsSolution p x → x 0 ∈ K →
          ∀ t, 0 ≤ t → x t = x 0) ∧
        IsTransversallyAsymptoticallyStable p
          (openSegment ℝ (endemic p 0) (endemic p 1)) K) ∧
    (∀ e ∈ stateSpace, field p e = 0 → 0 < e 1 → 0 < e 2 →
      reproductionNumber p 0 = reproductionNumber p 1)

end WantedExt.Biology.SIRSCompetitiveExclusionWanted
