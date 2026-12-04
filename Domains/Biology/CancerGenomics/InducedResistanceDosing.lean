/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.Control.Barbalat

/-!
# Time-optimal dosing with drug-induced resistance

Greene, Sanchez-Tapia and Sontag's two-population model of chemotherapy: sensitive (`x₁`) and
resistant (`x₂`) tumour fractions share a carrying capacity normalized to `1`, and a dose
`u(t) ∈ [0, M]` kills sensitive cells at per-capita rate `d u` and converts them to resistance at
rate `α u`, besides spontaneous conversion at rate `ε`; resistant cells grow at relative rate
`p_r ∈ [0, 1)` and are unaffected by the drug:

`ẋ₁ = (1 - x₁ - x₂) x₁ - (ε + α u) x₁ - d u x₁`, `ẋ₂ = p_r (1 - x₁ - x₂) x₂ + (ε + α u) x₁`,

that is, `ẋ = f(x) + u g(x)` with `g(x) = (-(α + d) x₁, α x₁)`. Here `d > 0`, `M > 0`, all other
rates are nonnegative, and the critical volume satisfies `0 < V_c < 1 - ε`. The control problem is
to maximize the time `t_c` during which `x₁ + x₂ ≤ V_c`.

Trajectories are Carathéodory solutions (integral form) for Borel-measurable doses with values
in `[0, M]`. The module proves the parts of the source's analysis that do not need the maximum
principle: the boundary control that holds the tumour volume, forward invariance of the simplex,
convergence to the fully resistant state `(0, 1)` when `ε > 0`, `p_r > 0` and `x(0) ≠ (0, 0)`,
the location of singular arcs of extremal lifts on the line `a x₁ + b x₂ = c`, their absence when
`α = 0` and `ε > 0`, and, for `α > 0`, the equivalence of the source's standing assumption
(49) with `c / a ≤ V_c` and `c / b ≤ V_c`.

## Main definitions

* `Params`, `drift`, `doseField`, `tumourVolume`: the model `ẋ = f(x) + u g(x)`.
* `IsAdmissible`, `IsTrajectory`, `IsBelowCritical`, `IsTimeOptimal`: the time-optimal problem.
* `boundaryControl`: the feedback `u_p(x) = (1 - x₁ - x₂)(x₁ + p_r x₂) / (d x₁)`.
* `lineA`, `lineB`, `lineC`: the coefficients `a`, `b`, `c` of the line of singular arcs.
* `switchingFunction`, `hamiltonian`, `adjointRate`, `IsExtremalLift`: the maximum principle.
* `HasSwitchingStructure`: controls of the form `(YX)ⁿ u_p Y`.

## Main results

* `volumeRate_eq_zero_iff`, `IsTrajectory.tumourVolume_const_iff`: on the critical line the dose
  that holds the tumour volume constant is `u_p`.
* `boundaryControl_of_tumourVolume_eq`, `div_le_boundaryControl`, `boundaryControl_le_iff`:
  `u_p` on the critical line, its lower bound `(1 - V_c) / d` and its feasibility threshold.
* `IsTrajectory.not_hold_of_lt`: holding at `V_c` never occurs when `M < (1 - V_c) / d`, for
  trajectories with `x(0) ∈ Ω` and `x₁(0) > 0`.
* `IsTrajectory.mem_simplex`, `IsTrajectory.fst_pos`: forward invariance of the simplex and
  positivity of the sensitive fraction.
* `IsTrajectory.tendsto_resistant`: for `ε > 0` and `p_r > 0`, every trajectory from
  `x(0) ∈ Ω \ {(0, 0)}` tends to `(0, 1)`.
* `IsExtremalLift.line_of_switchingFunction_eq_zero`,
  `IsExtremalLift.not_singular_of_alpha_eq_zero`: singular arcs lie on `a x₁ + b x₂ = c` and do
  not exist for `α = 0`, `ε > 0`.
* `standing_assumption_iff`: for `α > 0`, the source's condition (49) is
  `c / a ≤ V_c ∧ c / b ≤ V_c`.

## References

* J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, "Mathematical details on a cancer resistance
  model", *Frontiers in Bioengineering and Biotechnology* 8 (2020), 501, Sections 2–5,
  <https://doi.org/10.3389/fbioe.2020.00501>.
-/

open MeasureTheory Set Filter Topology Real

@[expose] public section

namespace Domains.Biology.CancerGenomics.InducedResistanceDosing

/-- **Parameters of the induced-resistance model.** The spontaneous conversion rate `ε ≥ 0`, the
drug-induced conversion rate `α ≥ 0`, the drug cytotoxicity `d > 0`, the relative growth rate
`0 ≤ p_r < 1` of resistant cells, the maximal dose `M > 0` and the critical volume `V_c` with
`0 < V_c < 1 - ε`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2 (system (1)) and Section 3, Eqs. (4) and
(5). -/
structure Params where
  /-- The spontaneous conversion rate `ε`. -/
  ε : ℝ
  /-- The drug-induced conversion rate `α`. -/
  α : ℝ
  /-- The drug cytotoxicity `d`. -/
  d : ℝ
  /-- The relative growth rate `p_r` of resistant cells. -/
  pr : ℝ
  /-- The maximal dose `M`. -/
  M : ℝ
  /-- The critical volume `V_c`. -/
  Vc : ℝ
  ε_nonneg : 0 ≤ ε
  α_nonneg : 0 ≤ α
  d_pos : 0 < d
  pr_nonneg : 0 ≤ pr
  pr_lt_one : pr < 1
  M_pos : 0 < M
  Vc_pos : 0 < Vc
  Vc_lt : Vc < 1 - ε

variable (P : Params)

/-- **Drift field.** The untreated vector field
`f(x) = ((1 - (x₁ + x₂)) x₁ - ε x₁, p_r (1 - (x₁ + x₂)) x₂ + ε x₁)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eq. (9). -/
def drift (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - (x.1 + x.2)) * x.1 - P.ε * x.1, P.pr * (1 - (x.1 + x.2)) * x.2 + P.ε * x.1)

/-- **Dose field.** The vector field `g(x) = (-(α + d) x₁, α x₁)` multiplying the dose.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eq. (10). -/
def doseField (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(P.α + P.d) * x.1, P.α * x.1)

/-- **Tumour volume.** `V(x) = x₁ + x₂`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Proposition 2. -/
def tumourVolume (x : ℝ × ℝ) : ℝ :=
  x.1 + x.2

/-- **Simplex of states.** `Ω = {x | x₁ ≥ 0, x₂ ≥ 0, x₁ + x₂ ≤ 1}`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (2). -/
def simplex : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- **Pre-failure region.** `Ω_c = {x | x₁ ≥ 0, x₂ ≥ 0, x₁ + x₂ ≤ V_c}`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eq. (14). -/
def preFailureRegion : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ P.Vc}

/-- **Admissible dose.** A Borel-measurable `u : ℝ → ℝ` with `0 ≤ u(t) ≤ M` at every time
`t`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eq. (4). -/
structure IsAdmissible (u : ℝ → ℝ) : Prop where
  /-- The dose is Borel measurable. -/
  measurable : Measurable u
  /-- The dose takes values in `[0, M]`. -/
  mem_Icc : ∀ t, u t ∈ Icc 0 P.M

/-- **Trajectory.** `x` solves `ẋ = f(x) + u g(x)` on `[0, ∞)` in the Carathéodory sense: `x` is
continuous on `[0, ∞)` and, for every `t ≥ 0` and each component `i`,
`xᵢ(t) = xᵢ(0) + ∫₀ᵗ (fᵢ(x(s)) + u(s) gᵢ(x(s))) ds`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, system (1), and Section 3, Eq. (8). -/
structure IsTrajectory (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) : Prop where
  /-- The state is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn x (Ici 0)
  /-- Integrated equation of the sensitive fraction. -/
  fst_eq : ∀ t, 0 ≤ t →
    (x t).1 = (x 0).1 + ∫ s in (0 : ℝ)..t, ((drift P (x s)).1 + u s * (doseField P (x s)).1)
  /-- Integrated equation of the resistant fraction. -/
  snd_eq : ∀ t, 0 ≤ t →
    (x t).2 = (x 0).2 + ∫ s in (0 : ℝ)..t, ((drift P (x s)).2 + u s * (doseField P (x s)).2)

/-- **Below the critical volume until `T`.** `x₁(t) + x₂(t) ≤ V_c` for every `t ∈ [0, T]`
(no condition when `T < 0`).
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eqs. (6) and (13). -/
def IsBelowCritical (x : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, tumourVolume (x t) ≤ P.Vc

/-- **Time-optimal dose.** From the initial state `x₀`, the admissible dose `u` with trajectory
`x` keeps the tumour below `V_c` on `[0, T]`, `T ≥ 0`, and every admissible dose `v` with a
trajectory `y` from `x₀` that stays below `V_c` on `[0, S]` has `S ≤ T`. This is the source's
problem (7) of maximizing the failure time `t_c(u)`, with `T` in the role of the optimal `t_c`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 3, Eqs. (6) and (7). -/
structure IsTimeOptimal (x₀ : ℝ × ℝ) (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) (T : ℝ) : Prop where
  /-- The dose is admissible. -/
  admissible : IsAdmissible P u
  /-- The state is a trajectory of the dose. -/
  trajectory : IsTrajectory P u x
  /-- The trajectory starts at `x₀`. -/
  init : x 0 = x₀
  /-- The failure time is nonnegative. -/
  nonneg : 0 ≤ T
  /-- The tumour stays below `V_c` on `[0, T]`. -/
  belowCritical : IsBelowCritical P x T
  /-- No admissible dose keeps the tumour below `V_c` longer. -/
  le : ∀ v y S, IsAdmissible P v → IsTrajectory P v y → y 0 = x₀ → IsBelowCritical P y S →
    S ≤ T

/-- **Boundary control.** The feedback `u_p(x) = (1 - (x₁ + x₂)) (x₁ + p_r x₂) / (d x₁)`, with
Lean's convention `u_p(x) = 0` when `x₁ = 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eq. (18). -/
noncomputable def boundaryControl (x : ℝ × ℝ) : ℝ :=
  (1 - (x.1 + x.2)) * (x.1 + P.pr * x.2) / (P.d * x.1)

/-- **Coefficient `a` of the singular line.** `a = α ((1 - p_r) + d / (α + d))`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eq. (37). -/
noncomputable def lineA : ℝ :=
  P.α * ((1 - P.pr) + P.d / (P.α + P.d))

/-- **Coefficient `b` of the singular line.** `b = α (1 - p_r) + d p_r`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eq. (38). -/
def lineB : ℝ :=
  P.α * (1 - P.pr) + P.d * P.pr

/-- **Level `c` of the singular line.** `c = α (1 - p_r) + ε d`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eq. (39). -/
def lineC : ℝ :=
  P.α * (1 - P.pr) + P.ε * P.d

/-- **Switching function.** `Φ(x, p) = ⟨p, g(x)⟩ = p₁ g₁(x) + p₂ g₂(x)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.2, Eq. (23). -/
def switchingFunction (p x : ℝ × ℝ) : ℝ :=
  p.1 * (doseField P x).1 + p.2 * (doseField P x).2

/-- **Hamiltonian.** `H(p₀, p, x, v) = -p₀ + ⟨p, f(x)⟩ + v Φ(x, p)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.2, Eq. (22). -/
def hamiltonian (p₀ : ℝ) (p x : ℝ × ℝ) (v : ℝ) : ℝ :=
  -p₀ + (p.1 * (drift P x).1 + p.2 * (drift P x).2) + v * switchingFunction P p x

/-- **Adjoint vector field.** The right-hand side of the adjoint equation at state `x`, dose `v`
and covector `p`:
`((2x₁ + x₂ + ε - 1) p₁ + (p_r x₂ - ε) p₂ + v ((α + d) p₁ - α p₂),
x₁ p₁ + p_r (2x₂ + x₁ - 1) p₂)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.2, Theorem 6, Eq. (24). -/
def adjointRate (x : ℝ × ℝ) (v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * x.1 + x.2 + P.ε - 1) * p.1 + (P.pr * x.2 - P.ε) * p.2 +
      v * ((P.α + P.d) * p.1 - P.α * p.2),
    x.1 * p.1 + P.pr * (2 * x.2 + x.1 - 1) * p.2)

/-- **Extremal lift on `[0, T]`.** For the dose `u` with trajectory `x`, a multiplier `p₀ ≥ 0`
and a covector `p` continuous on `[0, T]` that solves the adjoint equation in integral form,
`pᵢ(t) = pᵢ(0) + ∫₀ᵗ (adjointRate x(s) u(s) p(s))ᵢ ds` for `t ∈ [0, T]`, with
`(p₀, p(t)) ≠ 0` for every `t ∈ [0, T]`, such that for almost every `t ∈ [0, T]` the dose
`u(t)` minimizes `v ↦ H(p₀, p(t), x(t), v)` over `[0, M]` and `H(p₀, p(t), x(t), u(t)) = 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.2, Theorem 6. -/
structure IsExtremalLift (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) (T p₀ : ℝ) (p : ℝ → ℝ × ℝ) : Prop where
  /-- The multiplier of the objective is nonnegative. -/
  p₀_nonneg : 0 ≤ p₀
  /-- The covector is continuous on `[0, T]`. -/
  continuousOn : ContinuousOn p (Icc 0 T)
  /-- Integrated adjoint equation, first component. -/
  fst_eq : ∀ t ∈ Icc 0 T,
    (p t).1 = (p 0).1 + ∫ s in (0 : ℝ)..t, (adjointRate P (x s) (u s) (p s)).1
  /-- Integrated adjoint equation, second component. -/
  snd_eq : ∀ t ∈ Icc 0 T,
    (p t).2 = (p 0).2 + ∫ s in (0 : ℝ)..t, (adjointRate P (x s) (u s) (p s)).2
  /-- The multipliers never vanish together. -/
  ne_zero : ∀ t ∈ Icc 0 T, p₀ ≠ 0 ∨ p t ≠ 0
  /-- The dose minimizes the Hamiltonian almost everywhere. -/
  minimizes : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ v ∈ Icc 0 P.M,
    hamiltonian P p₀ (p t) (x t) (u t) ≤ hamiltonian P p₀ (p t) (x t) v
  /-- The Hamiltonian vanishes almost everywhere along the lift. -/
  hamiltonian_eq_zero : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), hamiltonian P p₀ (p t) (x t) (u t) = 0

/-- **Switching structure `(YX)ⁿ u_p Y` on `[0, T]`.** There are `n` and nondecreasing times
`0 = τ₀ ≤ τ₁ ≤ ⋯ ≤ τ_{2n+2} = T` such that, almost everywhere, `u = M` on `(τ_{2k}, τ_{2k+1})`
and `u = 0` on `(τ_{2k+1}, τ_{2k+2})` for `k < n`, `u(t) = u_p(x(t))` and
`x₁(t) + x₂(t) = V_c` on `(τ_{2n}, τ_{2n+1})`, and `u = M` on `(τ_{2n+1}, τ_{2n+2})`; an arc with
equal endpoints is absent.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3 (notation before Theorem 14) and Section
5, Theorem 17, Eq. (74). -/
def HasSwitchingStructure (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  ∃ n : ℕ, ∃ τ : ℕ → ℝ, Monotone τ ∧ τ 0 = 0 ∧ τ (2 * n + 2) = T ∧
    (∀ k < n, (∀ᵐ t, t ∈ Ioo (τ (2 * k)) (τ (2 * k + 1)) → u t = P.M) ∧
      (∀ᵐ t, t ∈ Ioo (τ (2 * k + 1)) (τ (2 * k + 2)) → u t = 0)) ∧
    (∀ᵐ t, t ∈ Ioo (τ (2 * n)) (τ (2 * n + 1)) → u t = boundaryControl P (x t)) ∧
    (∀ t ∈ Ioo (τ (2 * n)) (τ (2 * n + 1)), tumourVolume (x t) = P.Vc) ∧
    (∀ᵐ t, t ∈ Ioo (τ (2 * n + 1)) (τ (2 * n + 2)) → u t = P.M)

variable {P}

/-! ### The boundary control -/

/-- **Rate of change of the tumour volume.** For every state `x` and dose `v`, the volume
component of `f(x) + v g(x)` is `(1 - V(x)) (x₁ + p_r x₂) - d v x₁`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, proof of Proposition 4. -/
theorem volumeRate_eq (x : ℝ × ℝ) (v : ℝ) :
    (drift P x).1 + v * (doseField P x).1 + ((drift P x).2 + v * (doseField P x).2) =
      (1 - tumourVolume x) * (x.1 + P.pr * x.2) - P.d * v * x.1 := by
  simp only [drift, doseField, tumourVolume]
  ring

private theorem rate_eq_zero_iff {x : ℝ × ℝ} (hx : x.1 ≠ 0) (v : ℝ) :
    (1 - tumourVolume x) * (x.1 + P.pr * x.2) - P.d * v * x.1 = 0 ↔
      v = boundaryControl P x := by
  rw [boundaryControl, eq_div_iff (mul_ne_zero P.d_pos.ne' hx)]
  simp only [tumourVolume]
  constructor <;> intro h <;> linear_combination -h

/-- **Volume-neutral dose at a state** (Greene, Sanchez-Tapia and Sontag 2020, Eq. (18)). At
a state `x` with `x₁ ≠ 0`, the dose `v` makes the volume component of `f(x) + v g(x)` vanish if
and only if `v = u_p(x)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eqs. (17)–(18). -/
theorem volumeRate_eq_zero_iff {x : ℝ × ℝ} (hx : x.1 ≠ 0) (v : ℝ) :
    (drift P x).1 + v * (doseField P x).1 + ((drift P x).2 + v * (doseField P x).2) = 0 ↔
      v = boundaryControl P x := by
  rw [volumeRate_eq]
  exact rate_eq_zero_iff hx v

/-- **Boundary control on the critical line** (Greene, Sanchez-Tapia and Sontag 2020,
Proposition 3). If `x₁ + x₂ = V_c` and `x₁ ≠ 0`, then
`u_p(x) = (1 - V_c)(1 - p_r) / d + (1 - V_c) p_r V_c / (d x₁)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, proof of Proposition 3. -/
theorem boundaryControl_of_tumourVolume_eq {x : ℝ × ℝ} (hN : tumourVolume x = P.Vc)
    (hx : x.1 ≠ 0) :
    boundaryControl P x =
      (1 - P.Vc) * (1 - P.pr) / P.d + (1 - P.Vc) * P.pr * P.Vc / (P.d * x.1) := by
  have hd := P.d_pos.ne'
  simp only [tumourVolume] at hN
  rw [boundaryControl, hN]
  have hx2 : x.2 = P.Vc - x.1 := by linarith
  rw [hx2]
  field_simp
  ring

/-- **Lower bound of the boundary control.** If `x₁ + x₂ = V_c`, `x₁ > 0` and `x₂ ≥ 0`, then
`(1 - V_c) / d ≤ u_p(x)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eq. (18). -/
theorem div_le_boundaryControl {x : ℝ × ℝ} (hN : tumourVolume x = P.Vc) (hx1 : 0 < x.1)
    (hx2 : 0 ≤ x.2) : (1 - P.Vc) / P.d ≤ boundaryControl P x := by
  have hd := P.d_pos
  rw [boundaryControl, div_le_div_iff₀ hd (mul_pos hd hx1)]
  simp only [tumourVolume] at hN
  rw [hN]
  have hV : 0 ≤ 1 - P.Vc := by linarith [P.Vc_lt, P.ε_nonneg]
  have := mul_nonneg (mul_nonneg hV (mul_nonneg P.pr_nonneg hx2)) hd.le
  nlinarith

/-- **Feasibility of the boundary control** (Greene, Sanchez-Tapia and Sontag 2020,
Proposition 3). If `x₁ + x₂ = V_c`, `x₁ > 0` and `M > (1 - V_c)(1 - p_r) / d`, then `u_p(x) ≤ M`
if and only if `x₁ ≥ x₁* = p_r (1 - V_c) V_c / (d M - (1 - V_c)(1 - p_r))`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eqs. (19)–(20) and Proposition 3. -/
theorem boundaryControl_le_iff {x : ℝ × ℝ} (hN : tumourVolume x = P.Vc) (hx1 : 0 < x.1)
    (hM : (1 - P.Vc) * (1 - P.pr) < P.d * P.M) :
    boundaryControl P x ≤ P.M ↔
      P.pr * (1 - P.Vc) * P.Vc / (P.d * P.M - (1 - P.Vc) * (1 - P.pr)) ≤ x.1 := by
  have hd := P.d_pos
  have hK : 0 < P.d * P.M - (1 - P.Vc) * (1 - P.pr) := by linarith
  have hdx : 0 < P.d * x.1 := mul_pos hd hx1
  rw [boundaryControl_of_tumourVolume_eq hN hx1.ne', div_le_iff₀ hK, ← sub_nonneg]
  have e : P.M - ((1 - P.Vc) * (1 - P.pr) / P.d + (1 - P.Vc) * P.pr * P.Vc / (P.d * x.1)) =
      (x.1 * (P.d * P.M - (1 - P.Vc) * (1 - P.pr)) - P.pr * (1 - P.Vc) * P.Vc) /
        (P.d * x.1) := by
    field_simp
    ring
  rw [e, div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inl ⟨by linarith, hdx.le⟩

/-- **The source's standing assumption** (Greene, Sanchez-Tapia and Sontag 2020, Eq. (49)). For
`α > 0`, `c / a ≤ V_c` and `c / b ≤ V_c` hold if and only if
`ε ≤ α / (α + d) - (1 - V_c) / d · (α (1 - p_r) + α d / (α + d))` and
`ε ≤ p_r - (1 - V_c) / d · (α (1 - p_r) + d p_r)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eqs. (37)–(39) and (49). -/
theorem standing_assumption_iff (hα : 0 < P.α) :
    (lineC P / lineA P ≤ P.Vc ∧ lineC P / lineB P ≤ P.Vc) ↔
      (P.ε ≤ P.α / (P.α + P.d) -
          (1 - P.Vc) / P.d * (P.α * (1 - P.pr) + P.α * P.d / (P.α + P.d)) ∧
        P.ε ≤ P.pr - (1 - P.Vc) / P.d * (P.α * (1 - P.pr) + P.d * P.pr)) := by
  have hd := P.d_pos
  have had : 0 < P.α + P.d := by linarith
  have hp : 0 < 1 - P.pr := by linarith [P.pr_lt_one]
  have hA : 0 < lineA P := by
    unfold lineA
    have : 0 < P.d / (P.α + P.d) := div_pos hd had
    positivity
  have hB : 0 < lineB P := by
    unfold lineB
    have := mul_pos hα hp
    have := mul_nonneg hd.le P.pr_nonneg
    linarith
  have e1 : P.α / (P.α + P.d) -
      (1 - P.Vc) / P.d * (P.α * (1 - P.pr) + P.α * P.d / (P.α + P.d)) =
      (P.Vc * lineA P - P.α * (1 - P.pr)) / P.d := by
    unfold lineA
    field_simp
    ring
  have e2 : P.pr - (1 - P.Vc) / P.d * (P.α * (1 - P.pr) + P.d * P.pr) =
      (P.Vc * lineB P - P.α * (1 - P.pr)) / P.d := by
    unfold lineB
    field_simp
    ring
  rw [e1, e2, div_le_iff₀ hA, div_le_iff₀ hB, le_div_iff₀ hd, le_div_iff₀ hd]
  unfold lineC
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### Integral equations -/

private theorem IsAdmissible.intervalIntegrable {u : ℝ → ℝ} (hu : IsAdmissible P u) (a b : ℝ) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := P.M) measure_Ioc_lt_top.ne
    hu.measurable.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.mem_Icc t).1]
  exact (hu.mem_Icc t).2

/-- Variation of constants for `y = y(0) + ∫₀^τ (a y + b)` with `a`, `b` integrable. -/
private theorem eq_of_eq_add_integral {a b y : ℝ → ℝ} {t : ℝ}
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t)
    (hy : ContinuousOn y (uIcc 0 t))
    (heq : ∀ τ ∈ uIcc 0 t, y τ = y 0 + ∫ r in (0 : ℝ)..τ, (a r * y r + b r)) :
    y t * exp (-∫ r in (0 : ℝ)..t, a r) =
      y 0 + ∫ r in (0 : ℝ)..t, b r * exp (-∫ s in (0 : ℝ)..r, a s) := by
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hayb : IntervalIntegrable (fun r => a r * y r + b r) volume 0 t :=
    (ha.mul_continuousOn hy).add hb
  have hA := ha.absolutelyContinuousOnInterval_intervalIntegral h0
  have hI := hayb.absolutelyContinuousOnInterval_intervalIntegral h0
  have hAc : ContinuousOn (fun τ => ∫ r in (0 : ℝ)..τ, a r) (uIcc 0 t) := hA.continuousOn
  have hEc : ContinuousOn (fun τ => exp (-∫ r in (0 : ℝ)..τ, a r)) (uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn hAc.neg
  have hbE : IntervalIntegrable (fun r => b r * exp (-∫ s in (0 : ℝ)..r, a s)) volume 0 t :=
    hb.mul_continuousOn hEc
  have hJ := hbE.absolutelyContinuousOnInterval_intervalIntegral h0
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hAc
  obtain ⟨K, hK⟩ := (contDiff_exp.contDiffOn (s := Icc (-M) M) (n := 1)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hE : AbsolutelyContinuousOnInterval (fun τ => exp (-∫ r in (0 : ℝ)..τ, a r)) 0 t :=
    hK.comp_absolutelyContinuousOnInterval (g := fun τ => -∫ r in (0 : ℝ)..τ, a r)
      (fun τ hτ => by
        obtain ⟨h1, h2⟩ := abs_le.1 (by simpa [Real.norm_eq_abs] using hM τ hτ)
        exact ⟨by linarith, by linarith⟩) hA.neg
  set F : ℝ → ℝ := fun τ => (y 0 + ∫ r in (0 : ℝ)..τ, (a r * y r + b r)) *
    exp (-∫ r in (0 : ℝ)..τ, a r) - ∫ r in (0 : ℝ)..τ, b r * exp (-∫ s in (0 : ℝ)..r, a s)
    with hF
  have hFac : AbsolutelyContinuousOnInterval F 0 t :=
    (((contDiffOn_const (c := y 0)).absolutelyContinuousOnInterval.add hI).fun_mul hE).sub hJ
  have hd : ∀ᵐ x, x ∈ uIcc 0 t → HasDerivAt F 0 x := by
    filter_upwards [hayb.ae_hasDerivAt_integral, ha.ae_hasDerivAt_integral,
      hbE.ae_hasDerivAt_integral] with x h1 h2 h3 hx
    have hY := (h1 hx 0 h0).const_add (y 0)
    have hEx := ((h2 hx 0 h0).neg).exp
    convert (hY.mul hEx).sub (h3 hx 0 h0) using 1
    have := heq x hx
    rw [← this]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨C, hC⟩ := hFac.const_of_ae_hasDerivAt_zero hd
  have hFt := hC t right_mem_uIcc
  have hF0 := hC 0 h0
  simp only [hF, intervalIntegral.integral_same, neg_zero, exp_zero, add_zero, mul_one,
    sub_zero] at hF0 hFt
  rw [← heq t right_mem_uIcc] at hFt
  linarith

private theorem le_of_eq_add_integral {a b y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t)
    (hy : ContinuousOn y (uIcc 0 t))
    (heq : ∀ τ ∈ uIcc 0 t, y τ = y 0 + ∫ r in (0 : ℝ)..τ, (a r * y r + b r))
    (hbnn : ∀ r ∈ Icc 0 t, 0 ≤ b r) :
    y 0 * exp (∫ r in (0 : ℝ)..t, a r) ≤ y t := by
  have h := eq_of_eq_add_integral ha hb hy heq
  have hJ : 0 ≤ ∫ r in (0 : ℝ)..t, b r * exp (-∫ s in (0 : ℝ)..r, a s) :=
    intervalIntegral.integral_nonneg ht fun r hr => mul_nonneg (hbnn r hr) (exp_pos _).le
  have hE := exp_pos (∫ r in (0 : ℝ)..t, a r)
  have e : y t = (y t * exp (-∫ r in (0 : ℝ)..t, a r)) * exp (∫ r in (0 : ℝ)..t, a r) := by
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [e, h]
  nlinarith [mul_nonneg hJ hE.le]

namespace IsTrajectory

variable {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ}

private theorem cont (hx : IsTrajectory P u x) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn x (uIcc 0 t) :=
  hx.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)

private theorem nonneg_of_mem {t τ : ℝ} (ht : 0 ≤ t) (hτ : τ ∈ uIcc 0 t) : 0 ≤ τ := by
  rw [uIcc_of_le ht] at hτ
  exact hτ.1

/-- **Exponential formula for the sensitive fraction.** For an admissible dose `u` and a
trajectory `x`, for every `t ≥ 0`,
`x₁(t) = x₁(0) exp (∫₀ᵗ (1 - V(x(s)) - ε - (α + d) u(s)) ds)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, system (1). -/
theorem fst_eq_mul_exp (hu : IsAdmissible P u) (hx : IsTrajectory P u x) {t : ℝ} (ht : 0 ≤ t) :
    (x t).1 = (x 0).1 *
      exp (∫ s in (0 : ℝ)..t, (1 - tumourVolume (x s) - P.ε - (P.α + P.d) * u s)) := by
  have hc := hx.cont ht
  have ha : IntervalIntegrable (fun s => 1 - tumourVolume (x s) - P.ε - (P.α + P.d) * u s)
      volume 0 t := by
    have h1 : ContinuousOn (fun s => 1 - tumourVolume (x s) - P.ε) (uIcc 0 t) := by
      simp only [tumourVolume]
      fun_prop
    exact h1.intervalIntegrable.sub ((hu.intervalIntegrable 0 t).const_mul _)
  have h := eq_of_eq_add_integral (y := fun τ => (x τ).1) (b := fun _ => 0) ha
    intervalIntegrable_const (continuous_fst.comp_continuousOn hc) (fun τ hτ => by
      show (x τ).1 = (x 0).1 + _
      rw [hx.fst_eq τ (nonneg_of_mem ht hτ)]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [drift, doseField, tumourVolume]
      ring)
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at h
  calc (x t).1 = (x t).1 * exp (-∫ s in (0 : ℝ)..t,
          (1 - tumourVolume (x s) - P.ε - (P.α + P.d) * u s)) *
        exp (∫ s in (0 : ℝ)..t, (1 - tumourVolume (x s) - P.ε - (P.α + P.d) * u s)) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ = _ := by rw [h]

/-- **Positivity of the sensitive fraction.** For an admissible dose and a trajectory with
`x₁(0) > 0`, `x₁(t) > 0` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, discussion after Proposition 8. -/
theorem fst_pos (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h0 : 0 < (x 0).1) {t : ℝ}
    (ht : 0 ≤ t) : 0 < (x t).1 := by
  rw [hx.fst_eq_mul_exp hu ht]
  exact mul_pos h0 (exp_pos _)

/-- **Nonnegativity of the sensitive fraction.** For an admissible dose and a trajectory with
`x₁(0) ≥ 0`, `x₁(t) ≥ 0` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (2). -/
theorem fst_nonneg (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h0 : 0 ≤ (x 0).1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (x t).1 := by
  rw [hx.fst_eq_mul_exp hu ht]
  exact mul_nonneg h0 (exp_pos _).le

/-- **Invariance of the resistant axis.** For an admissible dose and a trajectory with
`x₁(0) = 0`, `x₁(t) = 0` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, discussion after Proposition 8. -/
theorem fst_eq_zero (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h0 : (x 0).1 = 0)
    {t : ℝ} (ht : 0 ≤ t) : (x t).1 = 0 := by
  rw [hx.fst_eq_mul_exp hu ht, h0, zero_mul]

private theorem rate₁_intervalIntegrable (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (drift P (x s)).1 + u s * (doseField P (x s)).1) volume 0 t := by
  have hc := hx.cont ht
  refine ContinuousOn.intervalIntegrable ?_ |>.add
    ((hu.intervalIntegrable 0 t).mul_continuousOn ?_)
  · simp only [drift]
    fun_prop
  · simp only [doseField]
    fun_prop

private theorem rate₂_intervalIntegrable (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (drift P (x s)).2 + u s * (doseField P (x s)).2) volume 0 t := by
  have hc := hx.cont ht
  refine ContinuousOn.intervalIntegrable ?_ |>.add
    ((hu.intervalIntegrable 0 t).mul_continuousOn ?_)
  · simp only [drift]
    fun_prop
  · simp only [doseField]
    fun_prop

/-- **Nonnegativity of the resistant fraction.** For an admissible dose and a trajectory with
`x₁(0) ≥ 0` and `x₂(0) ≥ 0`, `x₂(t) ≥ 0` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (2). -/
theorem snd_nonneg (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h1 : 0 ≤ (x 0).1)
    (h2 : 0 ≤ (x 0).2) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (x t).2 := by
  have hc := hx.cont ht
  have ha : IntervalIntegrable (fun s => P.pr * (1 - tumourVolume (x s))) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    simp only [tumourVolume]
    fun_prop
  have hb : IntervalIntegrable (fun s => (P.ε + P.α * u s) * (x s).1) volume 0 t :=
    (intervalIntegrable_const.add ((hu.intervalIntegrable 0 t).const_mul _)).mul_continuousOn
      (continuous_fst.comp_continuousOn hc)
  have h := le_of_eq_add_integral (y := fun τ => (x τ).2) ht ha hb
    (continuous_snd.comp_continuousOn hc) (fun τ hτ => by
      show (x τ).2 = (x 0).2 + _
      rw [hx.snd_eq τ (nonneg_of_mem ht hτ)]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [drift, doseField, tumourVolume]
      ring)
    (fun r hr => mul_nonneg (add_nonneg P.ε_nonneg (mul_nonneg P.α_nonneg (hu.mem_Icc r).1))
      (hx.fst_nonneg hu h1 hr.1))
  exact le_trans (mul_nonneg h2 (exp_pos _).le) h

/-- **Integrated volume equation.** For an admissible dose and a trajectory, for every `t ≥ 0`,
`V(x(t)) = V(x(0)) + ∫₀ᵗ ((1 - V(x(s))) (x₁(s) + p_r x₂(s)) - d u(s) x₁(s)) ds`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, proof of Proposition 4. -/
theorem tumourVolume_eq_add_integral (hu : IsAdmissible P u) (hx : IsTrajectory P u x) {t : ℝ}
    (ht : 0 ≤ t) :
    tumourVolume (x t) = tumourVolume (x 0) + ∫ s in (0 : ℝ)..t,
      ((1 - tumourVolume (x s)) * ((x s).1 + P.pr * (x s).2) - P.d * u s * (x s).1) := by
  have e : (∫ s in (0 : ℝ)..t,
      ((1 - tumourVolume (x s)) * ((x s).1 + P.pr * (x s).2) - P.d * u s * (x s).1)) =
      (∫ s in (0 : ℝ)..t, ((drift P (x s)).1 + u s * (doseField P (x s)).1)) +
        ∫ s in (0 : ℝ)..t, ((drift P (x s)).2 + u s * (doseField P (x s)).2) := by
    rw [← intervalIntegral.integral_add (rate₁_intervalIntegrable hu hx ht)
      (rate₂_intervalIntegrable hu hx ht)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [drift, doseField, tumourVolume]
    ring
  rw [e]
  simp only [tumourVolume]
  rw [hx.fst_eq t ht, hx.snd_eq t ht]
  ring

/-- **Volume at most one.** For an admissible dose and a trajectory with `x(0) ∈ Ω`,
`x₁(t) + x₂(t) ≤ 1` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (2). -/
theorem tumourVolume_le_one (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    (h0 : x 0 ∈ simplex) {t : ℝ} (ht : 0 ≤ t) : tumourVolume (x t) ≤ 1 := by
  have hc := hx.cont ht
  have ha : IntervalIntegrable (fun s => -((x s).1 + P.pr * (x s).2)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have hb : IntervalIntegrable (fun s => P.d * u s * (x s).1) volume 0 t :=
    ((hu.intervalIntegrable 0 t).const_mul P.d).mul_continuousOn
      (continuous_fst.comp_continuousOn hc)
  have hwc : ContinuousOn (fun τ => 1 - tumourVolume (x τ)) (uIcc 0 t) := by
    simp only [tumourVolume]
    fun_prop
  have h := le_of_eq_add_integral (y := fun τ => 1 - tumourVolume (x τ)) ht ha hb hwc
    (fun τ hτ => by
      show 1 - tumourVolume (x τ) = 1 - tumourVolume (x 0) + _
      rw [hx.tumourVolume_eq_add_integral hu (nonneg_of_mem ht hτ)]
      have e : ∫ r in (0 : ℝ)..τ, (-((x r).1 + P.pr * (x r).2) * (1 - tumourVolume (x r)) +
          P.d * u r * (x r).1) = -∫ s in (0 : ℝ)..τ, ((1 - tumourVolume (x s)) *
            ((x s).1 + P.pr * (x s).2) - P.d * u s * (x s).1) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s _ => ?_
        ring
      rw [e]
      ring)
    (fun r hr => mul_nonneg (mul_nonneg P.d_pos.le (hu.mem_Icc r).1)
      (hx.fst_nonneg hu h0.1 hr.1))
  have hw0 : 0 ≤ 1 - tumourVolume (x 0) := by
    simp only [tumourVolume]
    linarith [h0.2.2]
  have := le_trans (mul_nonneg hw0 (exp_pos _).le) h
  linarith

/-- **Forward invariance of the simplex** (Greene, Sanchez-Tapia and Sontag 2020, Section 2).
For an admissible dose and a trajectory with `x(0) ∈ Ω`, `x(t) ∈ Ω` for every `t ≥ 0`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (2). -/
theorem mem_simplex (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h0 : x 0 ∈ simplex)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ simplex :=
  ⟨hx.fst_nonneg hu h0.1 ht, hx.snd_nonneg hu h0.1 h0.2.1 ht, hx.tumourVolume_le_one hu h0 ht⟩

/-- **The boundary control holds the tumour volume** (Greene, Sanchez-Tapia and Sontag 2020,
Eq. (18)). Let `u` be an admissible dose with trajectory `x`, and let `0 ≤ t₀ ≤ t₁` with
`x₁(t) ≠ 0` for every `t ∈ [t₀, t₁]`. Then `V(x(t)) = V(x(t₀))` for every `t ∈ [t₀, t₁]` if and
only if `u(t) = u_p(x(t))` for almost every `t ∈ [t₀, t₁]`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eqs. (17)–(18). -/
theorem tumourVolume_const_iff (hu : IsAdmissible P u) (hx : IsTrajectory P u x) {t₀ t₁ : ℝ}
    (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (hne : ∀ t ∈ Icc t₀ t₁, (x t).1 ≠ 0) :
    (∀ t ∈ Icc t₀ t₁, tumourVolume (x t) = tumourVolume (x t₀)) ↔
      ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), u t = boundaryControl P (x t) := by
  set ρ : ℝ → ℝ := fun s =>
    (1 - tumourVolume (x s)) * ((x s).1 + P.pr * (x s).2) - P.d * u s * (x s).1 with hρ
  have ht₁ : 0 ≤ t₁ := h0.trans h01
  have hc := hx.cont ht₁
  have hρi : IntervalIntegrable ρ volume 0 t₁ := by
    have hg : ContinuousOn (fun s => (1 - tumourVolume (x s)) * ((x s).1 + P.pr * (x s).2))
        (uIcc 0 t₁) := by
      simp only [tumourVolume]
      fun_prop
    exact hg.intervalIntegrable.sub (((hu.intervalIntegrable 0 t₁).const_mul P.d).mul_continuousOn
      (continuous_fst.comp_continuousOn hc))
  have hsub : ∀ t ∈ Icc t₀ t₁,
      tumourVolume (x t) - tumourVolume (x t₀) = ∫ s in t₀..t, ρ s := by
    intro t ht
    have h0t : 0 ≤ t := h0.trans ht.1
    have e1 : tumourVolume (x t) = tumourVolume (x 0) + ∫ s in (0 : ℝ)..t, ρ s :=
      hx.tumourVolume_eq_add_integral hu h0t
    have e2 : tumourVolume (x t₀) = tumourVolume (x 0) + ∫ s in (0 : ℝ)..t₀, ρ s :=
      hx.tumourVolume_eq_add_integral hu h0
    have i1 : IntervalIntegrable ρ volume 0 t := hρi.mono_set (by
      rw [uIcc_of_le h0t, uIcc_of_le ht₁]
      exact Icc_subset_Icc_right ht.2)
    have i2 : IntervalIntegrable ρ volume 0 t₀ := hρi.mono_set (by
      rw [uIcc_of_le h0, uIcc_of_le ht₁]
      exact Icc_subset_Icc_right h01)
    have e3 := intervalIntegral.integral_interval_sub_left i1 i2
    linarith
  constructor
  · intro hconst
    have hzero : ∀ t ∈ Icc t₀ t₁, ∫ s in t₀..t, ρ s = 0 := fun t ht => by
      rw [← hsub t ht, hconst t ht, sub_self]
    have hρ' : IntervalIntegrable ρ volume t₀ t₁ := hρi.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le ht₁]
      exact Icc_subset_Icc_left h0)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hρ'.ae_hasDerivAt_integral] with s hs hsI
    have hsu : s ∈ uIcc t₀ t₁ := by
      rw [uIcc_of_le h01]
      exact Ioo_subset_Icc_self hsI
    have hd := hs hsu t₀ (by rw [uIcc_of_le h01]; exact left_mem_Icc.2 h01)
    have hd0 : HasDerivAt (fun τ => ∫ r in t₀..τ, ρ r) 0 s := by
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with τ hτ
      exact hzero τ (Ioo_subset_Icc_self hτ)
    have hρs : ρ s = 0 := hd.unique hd0
    exact (rate_eq_zero_iff (hne s (Ioo_subset_Icc_self hsI)) (u s)).1 hρs
  · intro hae t ht
    have hz : ∫ s in t₀..t, ρ s = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      filter_upwards [hae] with s hs hsI
      rw [uIoc_of_le ht.1] at hsI
      have hsI' : s ∈ Icc t₀ t₁ := ⟨hsI.1.le, hsI.2.trans ht.2⟩
      exact (rate_eq_zero_iff (hne s hsI') (u s)).2 (hs hsI')
    linarith [hsub t ht]

/-- **No holding below the critical dose.** Let `u` be an admissible dose with trajectory `x`,
`x(0) ∈ Ω` and `x₁(0) > 0`, and let `M < (1 - V_c) / d`. Then on no interval `[t₀, t₁]` with
`0 ≤ t₀ < t₁` is `x₁(t) + x₂(t) = V_c` for every `t`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.1, Eq. (18), and Section 5, Theorem 17. -/
theorem not_hold_of_lt (hu : IsAdmissible P u) (hx : IsTrajectory P u x) (h0 : x 0 ∈ simplex)
    (h01 : 0 < (x 0).1) {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁)
    (hM : P.M < (1 - P.Vc) / P.d) : ¬ ∀ t ∈ Icc t₀ t₁, tumourVolume (x t) = P.Vc := by
  intro hN
  have hne : ∀ t ∈ Icc t₀ t₁, (x t).1 ≠ 0 := fun t ht =>
    (hx.fst_pos hu h01 (ht₀.trans ht.1)).ne'
  have hae := (hx.tumourVolume_const_iff hu ht₀ hlt.le hne).1 (fun t ht => by
    rw [hN t ht, hN t₀ (left_mem_Icc.2 hlt.le)])
  have hfalse : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), False := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    filter_upwards [hae] with t h ht
    have h0t : 0 ≤ t := ht₀.trans ht.1
    have hge := div_le_boundaryControl (hN t ht) (hx.fst_pos hu h01 h0t)
      (hx.snd_nonneg hu h0.1 h0.2.1 h0t)
    have := (hu.mem_Icc t).2
    rw [← h ht] at hge
    linarith
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.ofReal_eq_zero] at hfalse
  linarith

private theorem abs_sub_le_of_eq_add_integral {y r : ℝ → ℝ} {K : ℝ}
    (hy : ∀ t, 0 ≤ t → y t = y 0 + ∫ s in (0 : ℝ)..t, r s)
    (hr : ∀ t, 0 ≤ t → IntervalIntegrable r volume 0 t) (hK : ∀ s, 0 ≤ s → |r s| ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |y t - y s| ≤ K * |t - s| := by
  rw [hy t ht, hy s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hr t ht) (hr s hs), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
  rw [Real.norm_eq_abs]
  apply hK
  rcases le_total s t with h | h
  · rw [uIoc_of_le h] at hz
    linarith [hz.1]
  · rw [uIoc_of_ge h] at hz
    linarith [hz.1]

private theorem uniformContinuousOn_of_abs_sub_le {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → |f t - f s| ≤ C * |t - s|) :
    UniformContinuousOn f (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro e he
  refine ⟨e / (|C| + 1), by positivity, fun a ha b hb hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  have h1 := h b hb a ha
  have h2 : C * |a - b| ≤ |C| * |a - b| :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  have h3 : |C| * |a - b| ≤ |C| * (e / (|C| + 1)) :=
    mul_le_mul_of_nonneg_left hab.le (abs_nonneg _)
  have h4 : |C| * (e / (|C| + 1)) < e := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  linarith

private theorem tendsto_integral_of_nonneg {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) (hnn : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hB : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, f s ≤ B) :
    ∃ L, Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 L) := by
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..(max t 0), f s with hGdef
  have hG : Monotone G := by
    intro a b hab
    have ha := le_max_right a 0
    have hb := le_max_right b 0
    have hab' : max a 0 ≤ max b 0 := max_le_max hab le_rfl
    have e := intervalIntegral.integral_interval_sub_left (hf _ hb) (hf _ ha)
    have hnn' : 0 ≤ ∫ s in (max a 0)..(max b 0), f s :=
      intervalIntegral.integral_nonneg hab' fun s hs => hnn s (ha.trans hs.1)
    simp only [hGdef]
    linarith
  have hbdd : BddAbove (range G) := ⟨B, by
    rintro _ ⟨t, rfl⟩
    exact hB _ (le_max_right t 0)⟩
  refine ⟨⨆ t, G t, (tendsto_atTop_ciSup hG hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [hGdef, max_eq_left ht]

/-- **Asymptotic resistance** (Greene, Sanchez-Tapia and Sontag 2020, Eq. (3)). Let `ε > 0` and
`p_r > 0`, and let `u` be an admissible dose with trajectory `x`, where `x(0) ∈ Ω` and
`x(0) ≠ (0, 0)`. Then `x(t) → (0, 1)` as `t → ∞`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 2, Eq. (3). -/
theorem tendsto_resistant (hε : 0 < P.ε) (hpr : 0 < P.pr) (hu : IsAdmissible P u)
    (hx : IsTrajectory P u x) (h0 : x 0 ∈ simplex) (hne : x 0 ≠ (0, 0)) :
    Tendsto x atTop (𝓝 (0, 1)) := by
  have hx1 : ∀ t, 0 ≤ t → 0 ≤ (x t).1 := fun t ht => hx.fst_nonneg hu h0.1 ht
  have hx2 : ∀ t, 0 ≤ t → 0 ≤ (x t).2 := fun t ht => hx.snd_nonneg hu h0.1 h0.2.1 ht
  have hV : ∀ t, 0 ≤ t → (x t).1 + (x t).2 ≤ 1 := fun t ht => hx.tumourVolume_le_one hu h0 ht
  have ir₁ := fun t (ht : 0 ≤ t) => rate₁_intervalIntegrable hu hx ht
  have ir₂ := fun t (ht : 0 ≤ t) => rate₂_intervalIntegrable hu hx ht
  have had : 0 ≤ P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
  have hr₁b : ∀ s, 0 ≤ s → |(drift P (x s)).1 + u s * (doseField P (x s)).1| ≤
      1 + P.ε + (P.α + P.d) * P.M := by
    intro s hs
    have h1 := hx1 s hs
    have h2 := hx2 s hs
    have h3 := hV s hs
    have hu0 := (hu.mem_Icc s).1
    have huM := (hu.mem_Icc s).2
    have e : (drift P (x s)).1 + u s * (doseField P (x s)).1 =
        (1 - ((x s).1 + (x s).2)) * (x s).1 - P.ε * (x s).1 - (P.α + P.d) * (u s * (x s).1) := by
      simp only [drift, doseField]
      ring
    have e1 : 0 ≤ (1 - ((x s).1 + (x s).2)) * (x s).1 := mul_nonneg (by linarith) h1
    have e2 : (1 - ((x s).1 + (x s).2)) * (x s).1 ≤ 1 := by nlinarith
    have e3 : P.ε * (x s).1 ≤ P.ε := by nlinarith [P.ε_nonneg]
    have e4 : 0 ≤ P.ε * (x s).1 := mul_nonneg P.ε_nonneg h1
    have e5 : u s * (x s).1 ≤ P.M := by nlinarith
    have e6 : 0 ≤ u s * (x s).1 := mul_nonneg hu0 h1
    have e7 : (P.α + P.d) * (u s * (x s).1) ≤ (P.α + P.d) * P.M :=
      mul_le_mul_of_nonneg_left e5 had
    have e8 : 0 ≤ (P.α + P.d) * (u s * (x s).1) := mul_nonneg had e6
    rw [e, abs_le]
    constructor <;> linarith
  have hr₂nn : ∀ s, 0 ≤ s → P.ε * (x s).1 + P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2 ≤
      (drift P (x s)).2 + u s * (doseField P (x s)).2 := by
    intro s hs
    have e : (drift P (x s)).2 + u s * (doseField P (x s)).2 =
        P.ε * (x s).1 + P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2 + P.α * (u s * (x s).1) := by
      simp only [drift, doseField]
      ring
    rw [e]
    have := mul_nonneg P.α_nonneg (mul_nonneg (hu.mem_Icc s).1 (hx1 s hs))
    linarith
  have hr₂b : ∀ s, 0 ≤ s → |(drift P (x s)).2 + u s * (doseField P (x s)).2| ≤
      P.pr + P.ε + P.α * P.M := by
    intro s hs
    have h1 := hx1 s hs
    have h2 := hx2 s hs
    have h3 := hV s hs
    have hu0 := (hu.mem_Icc s).1
    have huM := (hu.mem_Icc s).2
    have e : (drift P (x s)).2 + u s * (doseField P (x s)).2 =
        P.ε * (x s).1 + P.pr * ((1 - ((x s).1 + (x s).2)) * (x s).2) + P.α * (u s * (x s).1) := by
      simp only [drift, doseField]
      ring
    have e1 : 0 ≤ (1 - ((x s).1 + (x s).2)) * (x s).2 := mul_nonneg (by linarith) h2
    have e2 : (1 - ((x s).1 + (x s).2)) * (x s).2 ≤ 1 := by nlinarith
    have e3 : P.ε * (x s).1 ≤ P.ε := by nlinarith [P.ε_nonneg]
    have e4 : 0 ≤ P.ε * (x s).1 := mul_nonneg P.ε_nonneg h1
    have e5 : u s * (x s).1 ≤ P.M := by nlinarith
    have e6 : 0 ≤ u s * (x s).1 := mul_nonneg hu0 h1
    have e7 : P.α * (u s * (x s).1) ≤ P.α * P.M := mul_le_mul_of_nonneg_left e5 P.α_nonneg
    have e8 : 0 ≤ P.α * (u s * (x s).1) := mul_nonneg P.α_nonneg e6
    have e9 : P.pr * ((1 - ((x s).1 + (x s).2)) * (x s).2) ≤ P.pr :=
      mul_le_of_le_one_right P.pr_nonneg e2
    have e10 : 0 ≤ P.pr * ((1 - ((x s).1 + (x s).2)) * (x s).2) := mul_nonneg P.pr_nonneg e1
    rw [e, abs_le]
    constructor <;> linarith
  have lip₁ := fun {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) =>
    abs_sub_le_of_eq_add_integral (y := fun t => (x t).1) hx.fst_eq ir₁ hr₁b hs ht
  have lip₂ := fun {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) =>
    abs_sub_le_of_eq_add_integral (y := fun t => (x t).2) hx.snd_eq ir₂ hr₂b hs ht
  -- the increment of `x₂` bounds the integrals of `ε x₁` and `p_r (1 - V) x₂`
  have hincr : ∀ t, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, (P.ε * (x s).1 + P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2) ≤ 1 := by
    intro t ht
    have hc : ContinuousOn x (uIcc 0 t) := hx.cont ht
    have hmono := intervalIntegral.integral_mono_on ht
      (by apply ContinuousOn.intervalIntegrable; fun_prop) (ir₂ t ht)
      fun s hs => hr₂nn s hs.1
    have := hx.snd_eq t ht
    linarith [hx2 0 le_rfl, hV t ht, hx1 t ht]
  have hcf : ∀ t, 0 ≤ t → ContinuousOn x (uIcc 0 t) := fun t ht => hx.cont ht
  -- `ε x₁ → 0`
  have hg : Tendsto (fun s => P.ε * (x s).1) atTop (𝓝 0) := by
    obtain ⟨L, hL⟩ := tendsto_integral_of_nonneg (f := fun s => P.ε * (x s).1) (B := 1)
      (fun t ht => by have := hcf t ht; apply ContinuousOn.intervalIntegrable; fun_prop)
      (fun s hs => mul_nonneg P.ε_nonneg (hx1 s hs)) (fun t ht => by
        have hc := hcf t ht
        refine le_trans (intervalIntegral.integral_mono_on ht
          (by apply ContinuousOn.intervalIntegrable; fun_prop)
          (by apply ContinuousOn.intervalIntegrable; fun_prop) fun s hs => ?_) (hincr t ht)
        have := mul_nonneg (mul_nonneg P.pr_nonneg (by linarith [hV s hs.1] :
          0 ≤ 1 - ((x s).1 + (x s).2))) (hx2 s hs.1)
        linarith)
    refine MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto ?_ hL
    refine uniformContinuousOn_of_abs_sub_le (C := P.ε * (1 + P.ε + (P.α + P.d) * P.M))
      fun s hs t ht => ?_
    rw [← mul_sub, abs_mul, abs_of_pos hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip₁ hs ht) hε.le
  have hlim₁ : Tendsto (fun s => (x s).1) atTop (𝓝 0) := by
    have := hg.const_mul P.ε⁻¹
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    field_simp
  -- `x₂` increases to a limit `L`
  have hmono₂ : ∀ a b, 0 ≤ a → a ≤ b → (x a).2 ≤ (x b).2 := by
    intro a b ha hab
    have hb := ha.trans hab
    have e := intervalIntegral.integral_interval_sub_left (ir₂ b hb) (ir₂ a ha)
    have hnn : 0 ≤ ∫ s in a..b, ((drift P (x s)).2 + u s * (doseField P (x s)).2) :=
      intervalIntegral.integral_nonneg hab fun s hs => by
        have h1 := hr₂nn s (ha.trans hs.1)
        have := mul_nonneg P.ε_nonneg (hx1 s (ha.trans hs.1))
        have := mul_nonneg (mul_nonneg P.pr_nonneg (by linarith [hV s (ha.trans hs.1)] :
          0 ≤ 1 - ((x s).1 + (x s).2))) (hx2 s (ha.trans hs.1))
        linarith
    rw [hx.snd_eq b hb, hx.snd_eq a ha]
    linarith
  set G : ℝ → ℝ := fun t => (x (max t 0)).2 with hGdef
  have hGm : Monotone G := fun a b hab =>
    hmono₂ _ _ (le_max_right a 0) (max_le_max hab le_rfl)
  have hGb : BddAbove (range G) := ⟨1, by
    rintro _ ⟨t, rfl⟩
    have := hV (max t 0) (le_max_right t 0)
    have := hx1 (max t 0) (le_max_right t 0)
    simp only [hGdef]
    linarith⟩
  set L := ⨆ t, G t with hL
  have hlim₂ : Tendsto (fun s => (x s).2) atTop (𝓝 L) := by
    refine (tendsto_atTop_ciSup hGm hGb).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hGdef, max_eq_left ht]
  have hGle : ∀ t, 0 ≤ t → (x t).2 ≤ L := fun t ht => by
    have := le_ciSup hGb t
    simp only [hGdef, max_eq_left ht] at this
    exact this
  -- `p_r (1 - V) x₂ → 0`
  have hh : Tendsto (fun s => P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2) atTop (𝓝 0) := by
    obtain ⟨L', hL'⟩ := tendsto_integral_of_nonneg
      (f := fun s => P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2) (B := 1)
      (fun t ht => by have := hcf t ht; apply ContinuousOn.intervalIntegrable; fun_prop)
      (fun s hs => mul_nonneg (mul_nonneg P.pr_nonneg (by linarith [hV s hs])) (hx2 s hs))
      (fun t ht => by
        have hc := hcf t ht
        refine le_trans (intervalIntegral.integral_mono_on ht
          (by apply ContinuousOn.intervalIntegrable; fun_prop)
          (by apply ContinuousOn.intervalIntegrable; fun_prop) fun s hs => ?_) (hincr t ht)
        have := mul_nonneg P.ε_nonneg (hx1 s hs.1)
        linarith)
    refine MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto ?_ hL'
    refine uniformContinuousOn_of_abs_sub_le
      (C := P.pr * ((1 + P.ε + (P.α + P.d) * P.M) + 2 * (P.pr + P.ε + P.α * P.M)))
      fun s hs t ht => ?_
    have d1 := lip₁ hs ht
    have d2 := lip₂ hs ht
    have e : P.pr * (1 - ((x t).1 + (x t).2)) * (x t).2 -
        P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2 =
        P.pr * ((1 - ((x t).1 + (x t).2)) * ((x t).2 - (x s).2) -
          (x s).2 * (((x t).1 - (x s).1) + ((x t).2 - (x s).2))) := by
      ring
    rw [e, abs_mul, abs_of_nonneg P.pr_nonneg, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.pr_nonneg
    have a1 : |(1 - ((x t).1 + (x t).2)) * ((x t).2 - (x s).2)| ≤ |(x t).2 - (x s).2| := by
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [hx1 t ht, hx2 t ht, hV t ht]
    have a2 : |(x s).2 * (((x t).1 - (x s).1) + ((x t).2 - (x s).2))| ≤
        |(x t).1 - (x s).1| + |(x t).2 - (x s).2| := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_add_le _ _)
      rw [abs_le]
      constructor <;> linarith [hx1 s hs, hx2 s hs, hV s hs]
    have a3 : |(1 - ((x t).1 + (x t).2)) * ((x t).2 - (x s).2) -
        (x s).2 * (((x t).1 - (x s).1) + ((x t).2 - (x s).2))| ≤
        |(x t).2 - (x s).2| + (|(x t).1 - (x s).1| + |(x t).2 - (x s).2|) :=
      (abs_sub _ _).trans (add_le_add a1 a2)
    nlinarith [abs_nonneg (t - s)]
  have hh' : Tendsto (fun s => P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2) atTop
      (𝓝 (P.pr * (1 - (0 + L)) * L)) :=
    ((tendsto_const_nhds.sub (hlim₁.add hlim₂)).const_mul P.pr).mul hlim₂
  have hprod : P.pr * (1 - (0 + L)) * L = 0 := tendsto_nhds_unique hh' hh
  have hLpos : 0 < L := by
    rcases (hx2 0 le_rfl).lt_or_eq with h | h
    · exact h.trans_le (hGle 0 le_rfl)
    · have h10 : 0 < (x 0).1 := by
        rcases (hx1 0 le_rfl).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (Prod.ext h'.symm h.symm) hne
      have hc := hcf 1 zero_le_one
      have hpos : 0 < ∫ s in (0 : ℝ)..1, P.ε * (x s).1 :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          (by apply ContinuousOn.intervalIntegrable; fun_prop)
          (fun s hs => mul_pos hε (hx.fst_pos hu h10 hs.1.le)) zero_lt_one
      have hmono := intervalIntegral.integral_mono_on (f := fun s => P.ε * (x s).1) zero_le_one
        (by apply ContinuousOn.intervalIntegrable; fun_prop) (ir₂ 1 zero_le_one)
        fun s hs => by
          have := hr₂nn s hs.1
          have := mul_nonneg (mul_nonneg P.pr_nonneg (by linarith [hV s hs.1] :
            0 ≤ 1 - ((x s).1 + (x s).2))) (hx2 s hs.1)
          linarith
      have := hx.snd_eq 1 zero_le_one
      linarith [hGle 1 zero_le_one]
  have hL1 : L = 1 := by
    have h1 : (1 - L) * L = 0 := by
      have := (mul_eq_zero.1 (show P.pr * ((1 - L) * L) = 0 by linear_combination hprod))
      exact this.resolve_left hpr.ne'
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact absurd h hLpos.ne'
  rw [hL1] at hlim₂
  exact hlim₁.prodMk_nhds hlim₂

end IsTrajectory

/-! ### Singular arcs -/

namespace IsExtremalLift

variable {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T p₀ : ℝ} {p : ℝ → ℝ × ℝ}

private theorem switching_eq (q y : ℝ × ℝ) :
    switchingFunction P q y = y.1 * (P.α * q.2 - (P.α + P.d) * q.1) := by
  simp only [switchingFunction, doseField]
  ring

private theorem hasDerivAt_of_eq_add_integral {y r : ℝ → ℝ} {T s : ℝ} (hT : 0 ≤ T)
    (heq : ∀ τ ∈ Icc 0 T, y τ = y 0 + ∫ ρ in (0 : ℝ)..τ, r ρ) (hs : s ∈ Ioo 0 T)
    (hd : s ∈ uIcc 0 T → ∀ c ∈ uIcc 0 T, HasDerivAt (fun τ => ∫ ρ in c..τ, r ρ) (r s) s) :
    HasDerivAt y (r s) s := by
  have hU : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have h := (hd (by rw [hU]; exact Ioo_subset_Icc_self hs) 0
    (by rw [hU]; exact left_mem_Icc.2 hT)).const_add (y 0)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
  exact heq τ (Ioo_subset_Icc_self hτ)

/-- **Singular arcs lie on the line `a x₁ + b x₂ = c`** (Greene, Sanchez-Tapia and Sontag 2020,
Proposition 10). Let `u` be an admissible dose with trajectory `x` and `x₁(0) > 0`, let
`(p₀, p)` be an extremal lift of `(x, u)` on `[0, T]`, and let `0 ≤ a` and `b ≤ T`. If the
switching function `Φ(x(t), p(t))` vanishes for every `t ∈ (a, b)`, then
`a' x₁(t) + b' x₂(t) = c'` for every `t ∈ (a, b)`, where `a'`, `b'`, `c'` are `lineA`, `lineB`
and `lineC`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Eqs. (37)–(45) and Proposition 10. -/
theorem line_of_switchingFunction_eq_zero (hu : IsAdmissible P u) (hx : IsTrajectory P u x)
    (hx0 : 0 < (x 0).1) (hp : IsExtremalLift P u x T p₀ p) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ T) (hΦ : ∀ t ∈ Ioo a b, switchingFunction P (p t) (x t) = 0) :
    ∀ t ∈ Ioo a b, lineA P * (x t).1 + lineB P * (x t).2 = lineC P := by
  rcases le_or_gt b a with hba | hab
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_lt.2 hba)
  have hT : 0 ≤ T := ha.trans (hab.le.trans hb)
  have hU : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hcx : ContinuousOn x (uIcc 0 T) :=
    hx.continuousOn.mono (by rw [hU]; exact Icc_subset_Ici_self)
  have hcp : ContinuousOn p (uIcc 0 T) := by
    rw [hU]
    exact hp.continuousOn
  have ir₁ := IsTrajectory.rate₁_intervalIntegrable hu hx hT
  have iq₁ : IntervalIntegrable (fun s => (adjointRate P (x s) (u s) (p s)).1) volume 0 T := by
    have hg : ContinuousOn (fun s => (2 * (x s).1 + (x s).2 + P.ε - 1) * (p s).1 +
        (P.pr * (x s).2 - P.ε) * (p s).2) (uIcc 0 T) := by
      fun_prop
    have hh : ContinuousOn (fun s => (P.α + P.d) * (p s).1 - P.α * (p s).2) (uIcc 0 T) := by
      fun_prop
    exact hg.intervalIntegrable.add ((hu.intervalIntegrable 0 T).mul_continuousOn hh)
  have iq₂ : IntervalIntegrable (fun s => (adjointRate P (x s) (u s) (p s)).2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    simp only [adjointRate]
    fun_prop
  have hae : ∀ᵐ s, s ∈ Ioo a b → lineA P * (x s).1 + lineB P * (x s).2 = lineC P := by
    have hH := hp.hamiltonian_eq_zero
    rw [ae_restrict_iff' measurableSet_Icc] at hH
    filter_upwards [ir₁.ae_hasDerivAt_integral, iq₁.ae_hasDerivAt_integral,
      iq₂.ae_hasDerivAt_integral, hH] with s h1 h2 h3 h4 hs
    have hs0 : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
    have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs0
    have dx := hasDerivAt_of_eq_add_integral hT (fun τ hτ => hx.fst_eq τ hτ.1) hs0 h1
    have dp₁ := hasDerivAt_of_eq_add_integral hT hp.fst_eq hs0 h2
    have dp₂ := hasDerivAt_of_eq_add_integral hT hp.snd_eq hs0 h3
    have dΦ := dx.mul ((dp₂.const_mul P.α).sub (dp₁.const_mul (P.α + P.d)))
    have dΦ0 : HasDerivAt (fun τ => (x τ).1 * (P.α * (p τ).2 - (P.α + P.d) * (p τ).1)) 0 s := by
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with τ hτ
      rw [← switching_eq]
      exact hΦ τ hτ
    have hE := dΦ.unique dΦ0
    have hx1 : 0 < (x s).1 := hx.fst_pos hu hx0 hs0.1.le
    have hΦs := hΦ s hs
    rw [switching_eq] at hΦs
    have hr : P.α * (p s).2 - (P.α + P.d) * (p s).1 = 0 :=
      (mul_eq_zero.1 hΦs).resolve_left hx1.ne'
    have hHs := h4 hsI
    simp only [hamiltonian] at hHs
    rw [hΦ s hs, mul_zero, add_zero] at hHs
    have had : 0 < P.α + P.d := by linarith [P.α_nonneg, P.d_pos]
    have hp2 : (p s).2 ≠ 0 := by
      intro h20
      have h10 : (p s).1 = 0 := by
        rw [h20, mul_zero, zero_sub, neg_eq_zero] at hr
        exact (mul_eq_zero.1 hr).resolve_left had.ne'
      rcases hp.ne_zero s hsI with h | h
      · apply h
        rw [h10, h20] at hHs
        linarith
      · exact h (Prod.ext h10 h20)
    have hA : (P.α + P.d) * lineA P = P.α * ((1 - P.pr) * (P.α + P.d) + P.d) := by
      unfold lineA
      field_simp
    have key : (P.α + P.d) * (p s).2 * (x s).1 *
        (lineA P * (x s).1 + lineB P * (x s).2 - lineC P) = 0 := by
      simp only [drift, doseField, adjointRate, Pi.sub_apply] at hE
      unfold lineB lineC
      linear_combination (p s).2 * (x s).1 ^ 2 * hA - (P.α + P.d) * hE -
        (-(P.α + P.d) * ((1 - ((x s).1 + (x s).2)) * (x s).1 - P.ε * (x s).1) -
          ((1 - 2 * (x s).1 - (x s).2 - P.ε) * (-(P.α + P.d) * (x s).1) +
            (-(x s).1) * (P.α * (x s).1))) * hr
    have hne : (P.α + P.d) * (p s).2 * (x s).1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero had.ne' hp2) hx1.ne'
    have := (mul_eq_zero.1 key).resolve_left hne
    linarith
  have hxo : ContinuousOn x (Ioo a b) :=
    hx.continuousOn.mono fun t ht => le_of_lt (ha.trans_lt ht.1)
  have hEq := Measure.eqOn_open_of_ae_eq (μ := volume)
    (f := fun s => lineA P * (x s).1 + lineB P * (x s).2) (g := fun _ => lineC P) ?_ isOpen_Ioo
    (by fun_prop) continuousOn_const
  · exact fun t ht => hEq ht
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae

/-- **No singular arcs without induced resistance** (Greene, Sanchez-Tapia and Sontag 2020,
Theorem 13). Let `α = 0` and `ε > 0`, let `u` be an admissible dose with trajectory `x`,
`x(0) ∈ Ω` and `x₁(0) > 0`, and let `(p₀, p)` be an extremal lift of `(x, u)` on `[0, T]`. Then
for `0 ≤ a < b ≤ T` the switching function `Φ(x(t), p(t))` does not vanish at every
`t ∈ (a, b)`.
Source: J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, *Mathematical details on a cancer
resistance model*, Frontiers in Bioengineering and Biotechnology 8 (2020), 501,
<https://doi.org/10.3389/fbioe.2020.00501>, Section 4.3, Proposition 10 and Theorem 13. -/
theorem not_singular_of_alpha_eq_zero (hα : P.α = 0) (hε : 0 < P.ε) (hu : IsAdmissible P u)
    (hx : IsTrajectory P u x) (h0 : x 0 ∈ simplex) (hx0 : 0 < (x 0).1)
    (hp : IsExtremalLift P u x T p₀ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ¬ ∀ t ∈ Ioo a b, switchingFunction P (p t) (x t) = 0 := by
  intro hΦ
  have hL := hp.line_of_switchingFunction_eq_zero hu hx hx0 ha hb hΦ
  have hlin : ∀ t ∈ Ioo a b, P.pr * (x t).2 = P.ε := by
    intro t ht
    have h := hL t ht
    rw [lineA, lineB, lineC, hα] at h
    have h' : P.d * (P.pr * (x t).2 - P.ε) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 h').resolve_left P.d_pos.ne']
  have ht₁ : a + (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have ht₂ : a + 2 * (b - a) / 3 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlt : a + (b - a) / 3 < a + 2 * (b - a) / 3 := by linarith
  have e₁ := hlin _ ht₁
  have e₂ := hlin _ ht₂
  have hpr : P.pr ≠ 0 := by
    intro h
    rw [h, zero_mul] at e₁
    linarith
  have heq : (x (a + 2 * (b - a) / 3)).2 = (x (a + (b - a) / 3)).2 :=
    mul_left_cancel₀ hpr (e₂.trans e₁.symm)
  have h0₁ : 0 ≤ a + (b - a) / 3 := by linarith
  have h0₂ : 0 ≤ a + 2 * (b - a) / 3 := by linarith
  have i₂ := IsTrajectory.rate₂_intervalIntegrable hu hx h0₂
  have i₁ := IsTrajectory.rate₂_intervalIntegrable hu hx h0₁
  have hsub := intervalIntegral.integral_interval_sub_left i₂ i₁
  have hpos : 0 < ∫ s in (a + (b - a) / 3)..(a + 2 * (b - a) / 3),
      ((drift P (x s)).2 + u s * (doseField P (x s)).2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) hlt
    · exact i₂.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le h0₂]
        exact Icc_subset_Icc_left h0₁)
    · have hs0 : 0 ≤ s := h0₁.trans hs.1.le
      have hV := hx.tumourVolume_le_one hu h0 hs0
      have hx2 := hx.snd_nonneg hu h0.1 h0.2.1 hs0
      have hx1 := hx.fst_pos hu hx0 hs0
      simp only [drift, doseField, hα, zero_mul, mul_zero, add_zero]
      simp only [tumourVolume] at hV
      have : 0 ≤ P.pr * (1 - ((x s).1 + (x s).2)) * (x s).2 :=
        mul_nonneg (mul_nonneg P.pr_nonneg (by linarith)) hx2
      nlinarith [mul_pos hε hx1]
  rw [hx.snd_eq _ h0₂, hx.snd_eq _ h0₁] at heq
  linarith

end IsExtremalLift

end Domains.Biology.CancerGenomics.InducedResistanceDosing
