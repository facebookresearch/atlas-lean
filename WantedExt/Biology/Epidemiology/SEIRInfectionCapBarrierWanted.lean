/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ConstrainedSEIRControl

/-!
# Barrier sets for the controlled SEIR infection cap

The constrained SEIR model and its admissible inputs and trajectories come from
`Domains.Biology.Epidemiology.ConstrainedSEIRControl`. This module complements the pointwise
SEIR tangency, adjoint and contact results in
`Domains.Biology.Epidemiology.SIRInfectionCapBarrier`.

It states the missing set-level result: necessary bounds on the usable cap faces and the
trajectory-level characterization of the barriers of the admissible and maximal robust positively
invariant sets. It does not assert a closed-form equation for either whole set.

## References

* [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
  Invariant Sets* (arXiv:2109.05754v1, §§4.2 and 5.2, pp. 11–14)][esterhuizen2021epidemic].
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.ConstrainedSEIRControl

namespace WantedExt.Biology.Epidemiology.SEIRInfectionCapBarrierWanted

noncomputable section

/-- The parameters of the controlled SEIR infection-cap model, with the lower and upper contact
rates stored as `betaMin` and `betaNom`, and the lower and upper removal rates stored as
`gammaNom` and `gammaMax`. This adapter to `ConstrainedSEIRControl.Params` is derived here.

Source: The names and bounds come from [W. Esterhuizen, J. Lévine and S. Streif,
*Epidemic Management with Admissible and Robust Invariant Sets* (§4.2, p. 11; §5.2,
p. 14)][esterhuizen2021epidemic]; the adapter is derived here. -/
def parameters (eta betaMin betaMax gammaMin gammaMax iMax : ℝ) : Params where
  eta := eta
  betaMin := betaMin
  betaNom := betaMax
  gammaNom := gammaMin
  gammaMax := gammaMax
  iMax := iMax

/-- Whether a barrier belongs to the admissible set or the maximal robust positively invariant
set. This tag packages the two parallel constructions of the source.

Source: Derived here to package the admissible and robust constructions in
[W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§§4.2 and 5.2, pp. 11–14)][esterhuizen2021epidemic]. -/
inductive BarrierKind where
  | admissible
  | robust
  deriving DecidableEq

/-- The contact rate used immediately before tangency: `β_min` for the admissible barrier and
`β_max` for the robust barrier.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, p. 11; §5.2, p. 14)][esterhuizen2021epidemic]. -/
def tangentContact (p : Params) : BarrierKind → ℝ
  | .admissible => p.betaMin
  | .robust => p.betaNom

/-- The removal rate used immediately before tangency: `γ_max` for the admissible barrier and
`γ_min` for the robust barrier.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, p. 11; §5.2, p. 14)][esterhuizen2021epidemic]. -/
def tangentRemoval (p : Params) : BarrierKind → ℝ
  | .admissible => p.gammaMax
  | .robust => p.gammaNom

/-- The upper bound on the susceptible coordinate of a tangent point, equations (33) and (37).

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, (33), p. 12; §5.2, (35), (37), p. 14; §8.2.1,
p. 21)][esterhuizen2021epidemic]. Equation (37) prints
`1 - (γ_min / η - 1) I_max`; the `+ 1` used here is derived from the simplex bound in (35) and
agrees with the equivalent expression `1 - γ_min I_max / η - I_max` on p. 21. -/
def tangentSusceptibleBound (p : Params) (kind : BarrierKind) : ℝ :=
  min (tangentRemoval p kind / tangentContact p kind)
    (1 - (tangentRemoval p kind / p.eta + 1) * p.iMax)

/-- The segment of ultimate tangency on the infection cap, equations (30), (33), (35) and (37).
The `admissible` segment has `E = γ_max I_max / η`; the `robust` segment has
`E = γ_min I_max / η`.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, (30), (33), pp. 11–12; §5.2, (35), (37),
p. 14)][esterhuizen2021epidemic]. -/
def tangentSegment (p : Params) (kind : BarrierKind) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧ x.2.2 = p.iMax ∧
    x.2.1 = tangentRemoval p kind * p.iMax / p.eta ∧
    x.1 ≤ tangentSusceptibleBound p kind}

/-- The maximal robust positively invariant set: the states in the constrained state space from
which every trajectory of every admissible contact/removal input remains in the constrained state
space for all nonnegative times. This is Definition 3.3 specialized to the controlled SEIR model.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (Definition 3.3, p. 7)][esterhuizen2021epidemic]. -/
def seirRobustSet (p : Params) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧
    ∀ beta gamma S E I, IsAdmissible p beta gamma → IsSolution p beta gamma S E I →
      (S 0, E 0, I 0) = x → ∀ t, 0 ≤ t → (S t, E t, I t) ∈ stateSet p}

/-- The necessary cap-face bound for the indicated set. The admissible face uses
`E ≤ γ_max I_max / η`; the robust face uses `E ≤ γ_min I_max / η`, together with the simplex
bound already imposed by `stateSet`.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, p. 11; §5.2, p. 14)][esterhuizen2021epidemic]. The source displays these
faces as equal to the usable parts, but its argument proves only the inclusion of the usable part
in this face; the reverse implication is not proved there. -/
def usableCapFace (p : Params) (kind : BarrierKind) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ stateSet p ∧ x.2.2 = p.iMax ∧
    x.2.1 ≤ min (tangentRemoval p kind * p.iMax / p.eta) (1 - x.1 - p.iMax)}

/-- The usable part `[∂X]₀` of a constrained set `X`: its frontier on the infection cap.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§3, p. 7)][esterhuizen2021epidemic]. -/
def usablePart (p : Params) (X : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  frontier X ∩ {x | x ∈ stateSet p ∧ x.2.2 = p.iMax}

/-- The interior barrier of a constrained set `X`: its frontier in the positive simplex and
strictly below the infection cap.

Source: The barrier `[∂X]₋` comes from
[W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§3, p. 7)][esterhuizen2021epidemic]; restricting it to the open positive simplex
is derived here to exclude ambient state-space faces. -/
def interiorBarrier (p : Params) (X : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  frontier X ∩ {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.1 + x.2.1 + x.2.2 < 1 ∧ x.2.2 < p.iMax}

/-- The two special subsets of each SEIR frontier from Remark 4.3: disease-free equilibria, and the
segment with no susceptible or exposed population.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (Remark 4.3, pp. 12–13)][esterhuizen2021epidemic]. -/
def axisBarrier (p : Params) : Set (ℝ × ℝ × ℝ) :=
  diseaseFree p ∪ {x | x ∈ stateSet p ∧ x.1 = 0 ∧ x.2.1 = 0}

/-- `t` is a switching time of `f` on `J`: both signs occur arbitrarily close to `t` in
`J`. This excludes zeros where the selected extreme does not change.

Source: Derived here as a point-set encoding of the switching rules in
[W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, (32), p. 11; §5.2, (36), p. 14)][esterhuizen2021epidemic]. -/
def IsSwitchingTimeOn (f : ℝ → ℝ) (J : Set ℝ) (t : ℝ) : Prop :=
  t ∈ J ∧ ∀ epsilon > 0, ∃ s ∈ J, ∃ u ∈ J,
    |s - t| < epsilon ∧ |u - t| < epsilon ∧ f s < 0 ∧ 0 < f u

/-- The switching times of `f` are isolated on `J`. This is the point-set packaging, derived here,
of the source's statement that the switching functions can switch only at isolated points.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (Proposition 4.3, p. 12; §5.2, p. 14)][esterhuizen2021epidemic]; the
point-set predicate is derived here. -/
def HasIsolatedSwitchesOn (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t, IsSwitchingTimeOn f J t →
    ∃ epsilon > 0, ∀ s, IsSwitchingTimeOn f J s → |s - t| < epsilon → s = t

/-- The bang-bang input rule selected by the two switching functions. At a zero of a switching
function the corresponding input is unrestricted, exactly as in equations (32) and (36).

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (§4.2, (32), p. 11; §5.2, (36), p. 14)][esterhuizen2021epidemic]. -/
def IsBarrierControl (p : Params) :
    BarrierKind → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Prop
  | .admissible, beta, gamma, lambdaOne, lambdaTwo, lambdaThree, t =>
      (lambdaTwo t - lambdaOne t < 0 → beta t = p.betaNom) ∧
      (0 < lambdaTwo t - lambdaOne t → beta t = p.betaMin) ∧
      (0 < lambdaThree t → gamma t = p.gammaMax) ∧
      (lambdaThree t < 0 → gamma t = p.gammaNom)
  | .robust, beta, gamma, lambdaOne, lambdaTwo, lambdaThree, t =>
      (lambdaTwo t - lambdaOne t < 0 → beta t = p.betaMin) ∧
      (0 < lambdaTwo t - lambdaOne t → beta t = p.betaNom) ∧
      (0 < lambdaThree t → gamma t = p.gammaNom) ∧
      (lambdaThree t < 0 → gamma t = p.gammaMax)

/-- The SEIR Hamiltonian `λᵀf` for state `(S,E,I)`, input `(β,γ)` and adjoint `λ`.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (Theorem 3.1, (15)–(16), pp. 7–8)][esterhuizen2021epidemic]. -/
def hamiltonian (p : Params) (beta gamma S E I lambdaOne lambdaTwo lambdaThree : ℝ) : ℝ :=
  beta * S * I * (lambdaTwo - lambdaOne) +
    p.eta * E * (lambdaThree - lambdaTwo) - gamma * I * lambdaThree

/-- A non-axis barrier trajectory starting at `x` and reaching the cap at time `T > 0`. It is an
admissible controlled-SEIR trajectory, remains in the constrained state space and strictly below
the cap before `T`, ends in the appropriate tangent segment, and carries the nonzero adjoint of
equation (31). Almost everywhere, its input obeys the bang-bang rule and its Hamiltonian is zero.
The switching functions have only isolated switching times, and the inputs are constant at the
indicated extremes immediately before contact. Packaging a source trajectory by its time-zero
point is derived here by time translation.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets* (Theorem 3.1, pp. 7–8; §4.2, (31), p. 11;
Props. 4.3–4.4, p. 12; §5.2, Prop. 5.2, p. 14)][esterhuizen2021epidemic]. -/
def IsBarrierTrajectory (p : Params) (kind : BarrierKind) (x : ℝ × ℝ × ℝ) : Prop :=
  ∃ (T : ℝ) (beta gamma S E I lambdaOne lambdaTwo lambdaThree : ℝ → ℝ),
    0 < T ∧ IsAdmissible p beta gamma ∧ IsSolution p beta gamma S E I ∧
    (S 0, E 0, I 0) = x ∧
    (∀ t ∈ Icc 0 T, (S t, E t, I t) ∈ stateSet p) ∧
    (∀ t ∈ Ico 0 T, I t < p.iMax) ∧
    (S T, E T, I T) ∈ tangentSegment p kind ∧
    ContinuousOn lambdaOne (Icc 0 T) ∧ ContinuousOn lambdaTwo (Icc 0 T) ∧
    ContinuousOn lambdaThree (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T,
      lambdaOne t = lambdaOne 0 +
        ∫ r in (0 : ℝ)..t, beta r * I r * (lambdaOne r - lambdaTwo r)) ∧
    (∀ t ∈ Icc 0 T,
      lambdaTwo t = lambdaTwo 0 +
        ∫ r in (0 : ℝ)..t, p.eta * (lambdaTwo r - lambdaThree r)) ∧
    (∀ t ∈ Icc 0 T,
      lambdaThree t = lambdaThree 0 +
        ∫ r in (0 : ℝ)..t,
          beta r * S r * (lambdaOne r - lambdaTwo r) + gamma r * lambdaThree r) ∧
    lambdaOne T = 0 ∧ lambdaTwo T = 0 ∧ lambdaThree T = 1 ∧
    (∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      IsBarrierControl p kind beta gamma lambdaOne lambdaTwo lambdaThree t ∧
        hamiltonian p (beta t) (gamma t) (S t) (E t) (I t)
          (lambdaOne t) (lambdaTwo t) (lambdaThree t) = 0) ∧
    HasIsolatedSwitchesOn (fun t => lambdaTwo t - lambdaOne t) (Ioo 0 T) ∧
    HasIsolatedSwitchesOn lambdaThree (Ioo 0 T) ∧
    ∀ᶠ t in 𝓝[<] T,
      beta t = tangentContact p kind ∧ gamma t = tangentRemoval p kind

/-- **Barriers of the admissible and robust invariant sets for the controlled SEIR infection cap.**
Let `η > 0`, `0 < β_min ≤ β_max`, `0 < γ_min ≤ γ_max` and `0 < I_max ≤ 1`, and use the
controlled SEIR model
`S' = -βSI`, `E' = βSI - ηE`, `I' = ηE - γI`
with `β(t) ∈ [β_min,β_max]` and `γ(t) ∈ [γ_min,γ_max]`.

The usable part of the admissible frontier is contained in the infection-cap face with
`E ≤ min (γ_max I_max / η) (1 - S - I_max)`; for the robust frontier replace `γ_max` by
`γ_min`. The source displays these relations as equalities, but its argument derives only the
necessary inclusions stated here; the reverse implications are not proved there and are not
asserted here. Each special axis segment of Remark 4.3 belongs to both frontiers. Every point of
the frontier in the positive simplex and strictly below the cap starts a trajectory satisfying the
admissible (respectively robust) adjoint and bang-bang conditions, ending on the tangent segment

`E = γ_max I_max / η`,
`0 ≤ S ≤ min (γ_max / β_min) (1 - (γ_max / η + 1) I_max)`

(respectively with `γ_min` and `β_max`). This is a trajectory-level frontier characterization; it
does not assert an analytic closed form for either full set. The definitions that package the
source's curves by their initial points and express isolated switching times by local sign changes
are derived here.

Source: [W. Esterhuizen, J. Lévine and S. Streif, *Epidemic Management with Admissible and Robust
Invariant Sets*, arXiv:2109.05754v1 (Definitions 3.1–3.3 and Theorem 3.1,
pp. 7–8; §4.2, (30)–(33), Props. 4.3–4.4 and Rem. 4.3, pp. 11–13; §5.2, (35)–(37)
and Prop. 5.2, p. 14)][esterhuizen2021epidemic]. -/
public theorem_wanted seir_admissible_and_robust_barriers
    (eta betaMin betaMax gammaMin gammaMax iMax : ℝ) :
    0 < eta → 0 < betaMin → betaMin ≤ betaMax →
    0 < gammaMin → gammaMin ≤ gammaMax → 0 < iMax → iMax ≤ 1 →
      let p := parameters eta betaMin betaMax gammaMin gammaMax iMax
      usablePart p (admissibleSet p) ⊆ usableCapFace p .admissible ∧
      usablePart p (seirRobustSet p) ⊆ usableCapFace p .robust ∧
      axisBarrier p ⊆ frontier (admissibleSet p) ∧
      interiorBarrier p (admissibleSet p) ⊆
        {x | IsBarrierTrajectory p .admissible x} ∧
      axisBarrier p ⊆ frontier (seirRobustSet p) ∧
      interiorBarrier p (seirRobustSet p) ⊆
        {x | IsBarrierTrajectory p .robust x}

end

end WantedExt.Biology.Epidemiology.SEIRInfectionCapBarrierWanted
