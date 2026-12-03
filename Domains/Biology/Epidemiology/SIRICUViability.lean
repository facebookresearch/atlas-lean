/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Viable and no-effort sets of the SIR model under an ICU constraint

The normalized SIR model has susceptible and infected fractions `(s, i)` in the triangle
`𝕋 = {(s, i) ∈ ℝ₊² | s + i ≤ 1}` (`triangle`), recovery rate `γ > 0`, and an intensive-care
capacity `i_M > 0`: the infected fraction must stay at most `i_M`. Two controls are considered:

* **vaccination** at rate `v(t) ∈ [0, v_M]`: `s' = -β s i - v(t) s`, `i' = β s i - γ i`;
* **transmission reduction (lockdown)** to a rate `b(t) ∈ [β_*, β]` with `0 < β_* < β`:
  `s' = -b(t) s i`, `i' = b(t) s i - γ i`.

Both are the controlled system `s' = -b(t) s i - v(t) s`, `i' = b(t) s i - γ i` (`IsTrajectory`),
with `b ≡ β` for vaccination and `v ≡ 0` for lockdown. For an initial state of `𝕋`, the *viable
set* (`viableSet`) is where some admissible control keeps `i(t) ≤ i_M` for all `t ≥ 0`; the
*no-effort set* (`noEffortSet`) is where the uncontrolled trajectory (`v ≡ 0`, resp. `b ≡ β`)
does; the *maximal forward invariant set* (`invariantSet`) is where every admissible control
does.

## Boundary curves

With `c = γ / β`, the uncontrolled orbit through the peak point `(c, i_M)` is
`i = i_M - s + c + c log (β s / γ)` (`peakOrbit`). Then

* `Γ_A(s) = i_M` for `s ≤ γ / β`, and `max 0 (i_M - s + γ/β + (γ/β) log (β s / γ))` for
  `s > γ / β` (`noEffortBoundary`), truncated at `0`;
* `Φ_B(s) = i_M` for `s ≤ γ / β_*`, `i_M - s + γ/β_* + (γ/β_*) log (β_* s / γ)` for
  `γ / β_* < s < s_M*`, and `0` for `s ≥ s_M*`, the root of that expression
  (`lockdownThreshold`, `lockdownBoundary`); it is `Γ_A` with `β` replaced by `β_*`
  (`lockdownBoundary_eq_noEffortBoundary`);
* `Γ_B(s) = i_M` for `s ≤ γ / β`, and for `s > γ / β` (and `v_M > 0`) the unique positive
  solution `i` of `F(s, i) = s + i - γ/β - i_M + (v_M/β) log (i / i_M) - (γ/β) log (β s / γ) = 0`
  (`vaccinationLevel`, `vaccinationBoundary`, `vaccinationBoundary_spec`), the
  maximal-vaccination orbit through `(γ / β, i_M)`; for `v_M = 0` it is `Γ_A`
  (`vaccinationBoundary_zero`).

`Γ_A` and `Γ_B`, hence `Φ_B`, are nonincreasing and continuous with values in `[0, i_M]`
(`noEffortBoundary_antitone`, `continuous_noEffortBoundary`, `vaccinationBoundary_antitone`,
`continuous_vaccinationBoundary`), and `Γ_A ≤ Φ_B`, `Γ_A ≤ Γ_B`
(`noEffortBoundary_le_lockdownBoundary`, `noEffortBoundary_le_vaccinationBoundary`).

## Main results

For trajectories with right derivatives at every time `t ≥ 0` (`IsTrajectory`), and any control
with values in the admissible interval:

* `invariantSet_vaccination`, `invariantSet_lockdown`, `noEffortSet_eq`,
  `noEffortSet_lockdown_eq`: in both models the maximal forward invariant set and the no-effort
  set are `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`;
* `viableSet_lockdown`: under lockdown the viable set is `{(s, i) ∈ 𝕋 | i ≤ Φ_B(s)}`;
* `viableSet_vaccination`: under vaccination the viable set is `{(s, i) ∈ 𝕋 | i ≤ Γ_B(s)}`.

The proofs compare trajectories with level sets of `s + i + w log i - c log s`
(`firstIntegral`): it is conserved along constant controls (`firstIntegral_const_eq`), monotone
along the other admissible controls while `s ≥ c`, and every trajectory that starts with
`s > c` and `i > 0` reaches `s = c`, where `i` peaks. The extreme constant controls have
trajectories (`exists_isTrajectory_const`). The same characterization for measurable controls
and absolutely continuous (Carathéodory) trajectories (`IsCaratheodoryTrajectory`) is
`WantedExt.Biology.Epidemiology.SIRICUViabilityWanted.viable_and_noEffort_sets`.

## References

* M. Della Rossa, L. Freddi and D. Goreac, *Optimality of vaccination for an SIR epidemic with
  an ICU constraint*, J. Optim. Theory Appl. 204 (2025), article 8; preprint arXiv:2407.08425
  (v3), Theorem 2.1, Remark 2.2, Definition 3.4 and Theorem 3.5.
* F. Avram, L. Freddi and D. Goreac, *Optimal control of a SIR epidemic with ICU constraints and
  target objectives*, Appl. Math. Comput. 418 (2022) 126816; preprint arXiv:2108.10589, Section 2
  (the lockdown model).
-/

@[expose] public noncomputable section

open Real Set MeasureTheory

namespace Domains.Biology.Epidemiology.SIRICUViability

/-! ### The state space and the boundary curves -/

/-- **The triangle of normalized SIR states.** `𝕋 = {(s, i) | 0 ≤ s, 0 ≤ i, s + i ≤ 1}`: the
susceptible fraction `s` and the infected fraction `i` of a population.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Remark 2.2. -/
def triangle : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- **Uncontrolled SIR orbit through the peak point.** For transmission rate `β`, recovery rate
`γ` and level `i_M`, `peakOrbit β γ iM s = i_M - s + γ/β + (γ/β) log (β s / γ)`: the infected
fraction at susceptible fraction `s > 0` on the orbit of `s' = -β s i`, `i' = β s i - γ i` through
`(γ / β, i_M)`, the level set of `s + i - (γ/β) log s` there. (Lean's `log` is `0` at `0`.)

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, equation (3.3). -/
def peakOrbit (β γ iM s : ℝ) : ℝ := iM - s + γ / β + γ / β * log (β * s / γ)

/-- **No-effort boundary `Γ_A`.** `Γ_A(s) = i_M` for `s ≤ γ / β`, and
`Γ_A(s) = max 0 (i_M - s + γ/β + (γ/β) log (β s / γ))` for `s > γ / β`: the curve of
equation (3.3) of the source, truncated at `0` where it becomes negative, so that the
infection-free states `(s, 0)` lie below it.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1), equation (3.3). -/
def noEffortBoundary (β γ iM s : ℝ) : ℝ :=
  if s ≤ γ / β then iM else max 0 (peakOrbit β γ iM s)

/-- **Lockdown threshold `s_M*`.** `s_M* = inf {s > γ / β_* | i_M - s + γ/β_* +
(γ/β_*) log (β_* s / γ) ≤ 0}`, which for `β_*, γ, i_M > 0` is the unique root of that expression
on `(γ / β_*, ∞)` (`lockdownThreshold_spec`).

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
def lockdownThreshold (βmin γ iM : ℝ) : ℝ :=
  sInf {s | γ / βmin < s ∧ peakOrbit βmin γ iM s ≤ 0}

/-- **Lockdown boundary `Φ_B`.** For the strongest admissible transmission rate `β_*`:
`Φ_B(s) = i_M` for `s ≤ γ / β_*`, `Φ_B(s) = i_M - s + γ/β_* + (γ/β_*) log (β_* s / γ)` for
`γ / β_* < s < s_M*` (`lockdownThreshold`), and `Φ_B(s) = 0` otherwise.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
def lockdownBoundary (βmin γ iM s : ℝ) : ℝ :=
  if s ≤ γ / βmin then iM
  else if s < lockdownThreshold βmin γ iM then peakOrbit βmin γ iM s else 0

/-- **Maximal-vaccination level function.** `F(s, i) = s + i - γ/β - i_M + (v_M/β) log (i / i_M)
- (γ/β) log (β s / γ)`; for `s, i > 0` it vanishes exactly on the orbit of the system with
constant vaccination `v ≡ v_M` through `(γ / β, i_M)`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2), equation (3.4). -/
def vaccinationLevel (β γ iM vM s i : ℝ) : ℝ :=
  s + i - γ / β - iM + vM / β * log (i / iM) - γ / β * log (β * s / γ)

/-- **Vaccination boundary `Γ_B`.** `Γ_B(s) = i_M` for `s ≤ γ / β`, and for `s > γ / β`,
`Γ_B(s) = inf {i > 0 | 0 ≤ F(s, i)}` with `F = vaccinationLevel β γ iM vM`. For `β, γ, i_M > 0`
and `v_M > 0` this is the unique positive solution `i` of `F(s, i) = 0`
(`vaccinationBoundary_spec`); for `v_M = 0` it is the no-effort boundary `Γ_A`
(`vaccinationBoundary_zero`).

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2). -/
def vaccinationBoundary (β γ iM vM s : ℝ) : ℝ :=
  if s ≤ γ / β then iM else sInf {i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM vM s i}

/-- **First integral of the SIR model with constant controls.** `s + i + w log i - c log s`.
With `c = γ / b` and `w = v₀ / b` it is constant along trajectories with constant transmission
rate `b > 0` and constant vaccination rate `v₀` while `s, i > 0` (`firstIntegral_const_eq`).

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 2.1 (4), equation (2.3). -/
def firstIntegral (c w s i : ℝ) : ℝ := s + i + w * log i - c * log s

/-! ### Controlled trajectories and the three sets -/

/-- **Trajectory of the controlled SIR model.** `(s, i)` is continuous on `[0, ∞)` and, at every
`t ≥ 0`, has right derivatives `s'(t) = -b(t) s(t) i(t) - v(t) s(t)` and
`i'(t) = b(t) s(t) i(t) - γ i(t)`, for a transmission rate `b` and a vaccination rate `v`.
Vaccination is `b ≡ β`; lockdown is `v ≡ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, system (1.1) (vaccination); Avram,
Freddi and Goreac, arXiv:2108.10589, Section 2 (lockdown). -/
structure IsTrajectory (γ : ℝ) (b v s i : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is continuous on `[0, ∞)`. -/
  continuousOn_susceptible : ContinuousOn s (Ici 0)
  /-- The infected fraction is continuous on `[0, ∞)`. -/
  continuousOn_infected : ContinuousOn i (Ici 0)
  /-- Susceptibles are infected at rate `b s i` and vaccinated at rate `v s`. -/
  hasDerivWithinAt_susceptible : ∀ t, 0 ≤ t →
    HasDerivWithinAt s (-(b t * s t * i t) - v t * s t) (Ici t) t
  /-- Infected individuals gain the new infections and recover at rate `γ`. -/
  hasDerivWithinAt_infected : ∀ t, 0 ≤ t →
    HasDerivWithinAt i (b t * s t * i t - γ * i t) (Ici t) t

/-- **Carathéodory trajectory of the controlled SIR model.** `s` and `i` are absolutely
continuous on every interval `[0, T]`, and for almost every `t > 0` they are differentiable with
`s'(t) = -b(t) s(t) i(t) - v(t) s(t)` and `i'(t) = b(t) s(t) i(t) - γ i(t)`: the solutions of the
source for measurable controls.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 2.1. -/
structure IsCaratheodoryTrajectory (γ : ℝ) (b v s i : ℝ → ℝ) : Prop where
  /-- The susceptible fraction is absolutely continuous on each `[0, T]`. -/
  absolutelyContinuousOnInterval_susceptible : ∀ T, 0 ≤ T →
    AbsolutelyContinuousOnInterval s 0 T
  /-- The infected fraction is absolutely continuous on each `[0, T]`. -/
  absolutelyContinuousOnInterval_infected : ∀ T, 0 ≤ T → AbsolutelyContinuousOnInterval i 0 T
  /-- The equations hold at almost every positive time. -/
  ae_hasDerivAt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    HasDerivAt s (-(b t * s t * i t) - v t * s t) t ∧ HasDerivAt i (b t * s t * i t - γ * i t) t

/-- **Admissible vaccination rate.** `v(t) ∈ [0, v_M]` for every `t ≥ 0`. -/
def IsVaccinationControl (vM : ℝ) (v : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t → v t ∈ Icc 0 vM

/-- **Admissible transmission rate under lockdown.** `b(t) ∈ [β_*, β]` for every `t ≥ 0`. -/
def IsLockdownControl (βmin β : ℝ) (b : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t → b t ∈ Icc βmin β

/-- **Viable set.** The states `x ∈ 𝕋` from which some control `u` with `admissible u` has a
trajectory `(s, i)` (`trajectory u s i`) with `(s(0), i(0)) = x` and `i(t) ≤ i_M` for all
`t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Definition 3.4. -/
def viableSet (admissible : (ℝ → ℝ) → Prop)
    (trajectory : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ ∃ u, admissible u ∧ ∃ s i, trajectory u s i ∧ s 0 = x.1 ∧ i 0 = x.2 ∧
    ∀ t, 0 ≤ t → i t ≤ iM}

/-- **Maximal forward invariant set.** The states `x ∈ 𝕋` such that for every control `u` with
`admissible u`, every trajectory `(s, i)` (`trajectory u s i`) with `(s(0), i(0)) = x` has
`i(t) ≤ i_M` for all `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Definition 3.4. -/
def invariantSet (admissible : (ℝ → ℝ) → Prop)
    (trajectory : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (iM : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ ∀ u, admissible u → ∀ s i, trajectory u s i → s 0 = x.1 → i 0 = x.2 →
    ∀ t, 0 ≤ t → i t ≤ iM}

/-- **No-effort set.** The states `x ∈ 𝕋` such that every trajectory `(s, i)` of the
uncontrolled system (`trajectory u₀ s i`) with `(s(0), i(0)) = x` has `i(t) ≤ i_M` for all
`t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Definition 3.4. -/
def noEffortSet (trajectory : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (u₀ : ℝ → ℝ) (iM : ℝ) :
    Set (ℝ × ℝ) :=
  {x | x ∈ triangle ∧ ∀ s i, trajectory u₀ s i → s 0 = x.1 → i 0 = x.2 → ∀ t, 0 ≤ t → i t ≤ iM}

/-! ### The boundary curves -/

section Curves

variable {β βmin β' γ iM vM s : ℝ}

private theorem log_rate (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) :
    log (β * s / γ) = log s - log (γ / β) := by
  have : s / (γ / β) = β * s / γ := by rw [div_div_eq_mul_div, mul_comm]
  rw [← this, log_div hs.ne' (div_pos hγ hβ).ne']

private theorem peakOrbit_eq (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) :
    peakOrbit β γ iM s = iM - s + γ / β + γ / β * (log s - log (γ / β)) := by
  rw [peakOrbit, log_rate hβ hγ hs]

/-- **The peak point lies on its orbit.** `peakOrbit β γ iM (γ / β) = i_M` for `β, γ > 0`. -/
theorem peakOrbit_self (hβ : 0 < β) (hγ : 0 < γ) : peakOrbit β γ iM (γ / β) = iM := by
  rw [peakOrbit, show β * (γ / β) / γ = 1 by field_simp, log_one]
  ring

/-- **The peak orbit stays below the peak.** `peakOrbit β γ iM s ≤ i_M` for `β, γ, s > 0`. -/
theorem peakOrbit_le (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s) : peakOrbit β γ iM s ≤ iM := by
  have h := log_le_sub_one_of_pos (show 0 < β * s / γ by positivity)
  have hc : 0 < γ / β := div_pos hγ hβ
  have e : γ / β * (β * s / γ - 1) = s - γ / β := by field_simp
  have := mul_le_mul_of_nonneg_left h hc.le
  rw [peakOrbit]
  linarith

/-- **The peak orbit decreases after the peak.** For `β, γ > 0`, `s ↦ peakOrbit β γ iM s` is
strictly decreasing on `[γ / β, ∞)`. -/
theorem peakOrbit_strictAntiOn (hβ : 0 < β) (hγ : 0 < γ) :
    StrictAntiOn (peakOrbit β γ iM) (Ici (γ / β)) := by
  intro s hs t ht hst
  have hc : 0 < γ / β := div_pos hγ hβ
  have hs0 : 0 < s := lt_of_lt_of_le hc hs
  have ht0 : 0 < t := hs0.trans hst
  rw [peakOrbit_eq hβ hγ hs0, peakOrbit_eq hβ hγ ht0]
  have h1 := log_lt_sub_one_of_pos (div_pos ht0 hs0)
    (by rw [Ne, div_eq_one_iff_eq hs0.ne']; exact hst.ne')
  rw [log_div ht0.ne' hs0.ne'] at h1
  have h2 : γ / β * (t / s - 1) ≤ t - s := by
    rw [div_sub_one hs0.ne', mul_div_assoc', div_le_iff₀ hs0]
    nlinarith [mem_Ici.1 hs]
  have := mul_lt_mul_of_pos_left h1 hc
  linarith

private theorem continuousOn_peakOrbit (hβ : 0 < β) (hγ : 0 < γ) :
    ContinuousOn (peakOrbit β γ iM) (Ioi 0) := by
  have h : ContinuousOn (fun s => log (β * s / γ)) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) fun s hs => (div_pos (mul_pos hβ hs) hγ).ne'
  exact ((continuousOn_const.sub continuousOn_id).add continuousOn_const).add
    (continuousOn_const.mul h)

private theorem log_lt_half {y : ℝ} (hy : 0 < y) : log y < y / 2 := by
  have h2 := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  have h := log_le_sub_one_of_pos (show 0 < y / 2 by positivity)
  have e : log y = log 2 + log (y / 2) := by
    rw [← log_mul two_ne_zero (by positivity)]
    congr 1
    ring
  linarith

private theorem exists_peakOrbit_neg (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ s, γ / β < s ∧ peakOrbit β γ iM s < 0 := by
  have hc : 0 < γ / β := div_pos hγ hβ
  refine ⟨2 * (|iM| + 2 * (γ / β)), by nlinarith [abs_nonneg iM], ?_⟩
  have hs : 0 < 2 * (|iM| + 2 * (γ / β)) := by positivity
  have h := log_lt_half (show 0 < β * (2 * (|iM| + 2 * (γ / β))) / γ by positivity)
  have e : γ / β * (β * (2 * (|iM| + 2 * (γ / β))) / γ / 2) = |iM| + 2 * (γ / β) := by
    field_simp
  have := mul_lt_mul_of_pos_left h hc
  rw [peakOrbit]
  linarith [le_abs_self iM]

private theorem lockdownThreshold_aux (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    ∃ r, γ / β < r ∧ peakOrbit β γ iM r = 0 ∧
      {s | γ / β < s ∧ peakOrbit β γ iM s ≤ 0} = Ici r := by
  have hc : 0 < γ / β := div_pos hγ hβ
  obtain ⟨s₁, hs₁, hneg⟩ := exists_peakOrbit_neg (iM := iM) hβ hγ
  have hcont : ContinuousOn (peakOrbit β γ iM) (Icc (γ / β) s₁) :=
    (continuousOn_peakOrbit hβ hγ).mono fun x hx => lt_of_lt_of_le hc hx.1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs₁.le hcont
    ⟨hneg.le, by rw [peakOrbit_self hβ hγ]; exact hiM.le⟩
  have hrc : γ / β < r := by
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h, peakOrbit_self hβ hγ] at hr0
      linarith
    · exact h
  refine ⟨r, hrc, hr0, Set.ext fun s => ⟨fun hs => ?_, fun hs => ⟨hrc.trans_le hs, ?_⟩⟩⟩
  · by_contra hlt
    have := peakOrbit_strictAntiOn (iM := iM) hβ hγ (mem_Ici.2 hs.1.le) (mem_Ici.2 hrc.le)
      (not_le.1 hlt)
    linarith [hs.2]
  · rcases eq_or_lt_of_le (mem_Ici.1 hs) with h | h
    · rw [← h, hr0]
    · have := peakOrbit_strictAntiOn (iM := iM) hβ hγ (mem_Ici.2 hrc.le)
        (mem_Ici.2 (hrc.trans h).le) h
      linarith

private theorem lockdownThreshold_eq (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    ∃ r, γ / β < r ∧ peakOrbit β γ iM r = 0 ∧
      {s | γ / β < s ∧ peakOrbit β γ iM s ≤ 0} = Ici r ∧ lockdownThreshold β γ iM = r := by
  obtain ⟨r, hrc, hr0, hset⟩ := lockdownThreshold_aux (iM := iM) hβ hγ hiM
  exact ⟨r, hrc, hr0, hset, by rw [lockdownThreshold, hset, csInf_Ici]⟩

/-- **The lockdown threshold is the root of the lockdown orbit.** For `β_*, γ, i_M > 0`,
`s_M* = lockdownThreshold β_* γ i_M` satisfies `s_M* > γ / β_*` and
`i_M - s_M* + γ/β_* + (γ/β_*) log (β_* s_M* / γ) = 0`, and it is the only root of this expression
on `(γ / β_*, ∞)`.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem lockdownThreshold_spec (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    γ / β < lockdownThreshold β γ iM ∧ peakOrbit β γ iM (lockdownThreshold β γ iM) = 0 ∧
      ∀ s, γ / β < s → peakOrbit β γ iM s = 0 → s = lockdownThreshold β γ iM := by
  obtain ⟨r, hrc, hr0, hset, hr⟩ := lockdownThreshold_eq (iM := iM) hβ hγ hiM
  rw [hr]
  refine ⟨hrc, hr0, fun s hs h0 => ?_⟩
  have h1 : s ∈ Ici r := by
    rw [← hset]
    exact ⟨hs, h0.le⟩
  rcases eq_or_lt_of_le (mem_Ici.1 h1) with h | h
  · exact h.symm
  · have := peakOrbit_strictAntiOn (iM := iM) hβ hγ (mem_Ici.2 hrc.le) (mem_Ici.2 hs.le) h
    linarith

/-- **`Φ_B` is `Γ_A` for the strongest lockdown.** For `β_*, γ, i_M > 0`, the lockdown boundary
`Φ_B` is the no-effort boundary `Γ_A` with `β` replaced by `β_*`: the threshold `s_M*` is where
the truncation at `0` starts.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem lockdownBoundary_eq_noEffortBoundary (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    lockdownBoundary β γ iM = noEffortBoundary β γ iM := by
  obtain ⟨r, hrc, hr0, hset, hr⟩ := lockdownThreshold_eq (iM := iM) hβ hγ hiM
  funext s
  unfold lockdownBoundary noEffortBoundary
  rw [hr]
  split_ifs with h1 h2
  · rfl
  · have hpos : 0 < peakOrbit β γ iM s := by
      by_contra hn
      have : s ∈ Ici r := by
        rw [← hset]
        exact ⟨not_le.1 h1, not_lt.1 hn⟩
      exact absurd (mem_Ici.1 this) (not_le.2 h2)
    exact (max_eq_right hpos.le).symm
  · have hs : s ∈ {s | γ / β < s ∧ peakOrbit β γ iM s ≤ 0} := by
      rw [hset]
      exact not_lt.1 h2
    exact (max_eq_left hs.2).symm

/-- **Bounds on `Γ_A`.** For `β, γ > 0` and `i_M ≥ 0`, `0 ≤ Γ_A(s) ≤ i_M`. -/
theorem noEffortBoundary_mem_Icc (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 ≤ iM) (s : ℝ) :
    noEffortBoundary β γ iM s ∈ Icc 0 iM := by
  unfold noEffortBoundary
  split_ifs with h
  · exact ⟨hiM, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hiM (peakOrbit_le hβ hγ
      (lt_trans (div_pos hγ hβ) (not_le.1 h)))⟩

/-- **`Γ_A` is nonincreasing.** For `β, γ > 0` and `i_M ≥ 0`, `Γ_A` is antitone on `ℝ`. -/
theorem noEffortBoundary_antitone (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 ≤ iM) :
    Antitone (noEffortBoundary β γ iM) := by
  intro s t hst
  have hc : 0 < γ / β := div_pos hγ hβ
  by_cases ht : t ≤ γ / β
  · simp only [noEffortBoundary, ht, hst.trans ht, ↓reduceIte, le_refl]
  · by_cases hs : s ≤ γ / β
    · have := (noEffortBoundary_mem_Icc hβ hγ hiM t).2
      simp only [noEffortBoundary, hs, ↓reduceIte] at this ⊢
      exact this
    · simp only [noEffortBoundary, hs, ht, ↓reduceIte]
      refine max_le_max le_rfl ?_
      rcases eq_or_lt_of_le hst with h | h
      · rw [h]
      · exact (peakOrbit_strictAntiOn hβ hγ (mem_Ici.2 (not_le.1 hs).le)
          (mem_Ici.2 (not_le.1 ht).le) h).le

/-- **`Γ_A` is continuous.** For `β, γ > 0` and `i_M ≥ 0`, `Γ_A` is continuous on `ℝ`: its two
branches agree at `s = γ / β`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Remark 3.6. -/
theorem continuous_noEffortBoundary (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 ≤ iM) :
    Continuous (noEffortBoundary β γ iM) := by
  have hc : 0 < γ / β := div_pos hγ hβ
  have hg : ContinuousOn (fun s => max 0 (peakOrbit β γ iM s)) {s | γ / β ≤ s} :=
    ((continuous_const (y := (0 : ℝ))).max continuous_id).comp_continuousOn
      ((continuousOn_peakOrbit hβ hγ).mono fun s hs => lt_of_lt_of_le hc hs)
  exact continuous_if_le continuous_id continuous_const continuousOn_const hg fun s hs => by
    rw [hs, peakOrbit_self hβ hγ, max_eq_right hiM]

/-- **`Γ_A` grows as transmission weakens.** For `0 < β' ≤ β` and `γ > 0`, `i_M ≥ 0`,
`Γ_A` computed with `β` lies below `Γ_A` computed with `β'`. -/
theorem noEffortBoundary_le_of_le (hβ' : 0 < β') (hle : β' ≤ β) (hγ : 0 < γ) (hiM : 0 ≤ iM)
    (s : ℝ) : noEffortBoundary β γ iM s ≤ noEffortBoundary β' γ iM s := by
  have hβ : 0 < β := hβ'.trans_le hle
  have hc : 0 < γ / β := div_pos hγ hβ
  have hcc : γ / β ≤ γ / β' := div_le_div_of_nonneg_left hγ.le hβ' hle
  by_cases h1 : s ≤ γ / β
  · simp only [noEffortBoundary, h1, h1.trans hcc, ↓reduceIte, le_refl]
  · by_cases h2 : s ≤ γ / β'
    · have := (noEffortBoundary_mem_Icc hβ hγ hiM s).2
      simp only [noEffortBoundary, h2, ↓reduceIte] at this ⊢
      exact this
    · simp only [noEffortBoundary, h1, h2, ↓reduceIte]
      refine max_le_max le_rfl ?_
      have hs : 0 < s := hc.trans (not_le.1 h1)
      rw [peakOrbit_eq hβ hγ hs, peakOrbit_eq hβ' hγ hs]
      have hc' : 0 < γ / β' := div_pos hγ hβ'
      have hlog := log_le_sub_one_of_pos (div_pos hc' hc)
      rw [log_div hc'.ne' hc.ne'] at hlog
      have h3 : γ / β * (log (γ / β') - log (γ / β)) ≤ γ / β' - γ / β := by
        have h := mul_le_mul_of_nonneg_left hlog hc.le
        have e : γ / β * (γ / β' / (γ / β) - 1) = γ / β' - γ / β := by field_simp
        linarith
      have h4 : 0 ≤ log s - log (γ / β') := by
        rw [← log_div hs.ne' hc'.ne']
        exact log_nonneg ((one_le_div hc').2 (not_le.1 h2).le)
      nlinarith

/-- **`Γ_A ≤ Φ_B`.** For `0 < β_* ≤ β`, `γ, i_M > 0`, the no-effort boundary lies below the
lockdown boundary.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem noEffortBoundary_le_lockdownBoundary (hβmin : 0 < βmin) (hle : βmin ≤ β) (hγ : 0 < γ)
    (hiM : 0 < iM) (s : ℝ) : noEffortBoundary β γ iM s ≤ lockdownBoundary βmin γ iM s := by
  rw [lockdownBoundary_eq_noEffortBoundary hβmin hγ hiM]
  exact noEffortBoundary_le_of_le hβmin hle hγ hiM.le s

private theorem vaccinationLevel_eq (s i : ℝ) :
    vaccinationLevel β γ iM vM s i = i - peakOrbit β γ iM s + vM / β * log (i / iM) := by
  rw [vaccinationLevel, peakOrbit]
  ring

private theorem vaccinationLevel_strictMonoOn (hβ : 0 < β) (hiM : 0 < iM) (hvM : 0 ≤ vM)
    (s : ℝ) : StrictMonoOn (vaccinationLevel β γ iM vM s) (Ioi 0) := by
  intro i hi j hj hij
  rw [vaccinationLevel_eq, vaccinationLevel_eq]
  have h := log_le_log (div_pos hi hiM) (div_le_div_of_nonneg_right hij.le hiM.le)
  have := mul_le_mul_of_nonneg_left h (div_nonneg hvM hβ.le)
  linarith

private theorem continuousOn_vaccinationLevel (hiM : 0 < iM) (s : ℝ) :
    ContinuousOn (vaccinationLevel β γ iM vM s) (Ioi 0) := by
  have h : ContinuousOn (fun i => log (i / iM)) (Ioi 0) :=
    ContinuousOn.log (by fun_prop) fun i hi => (div_pos hi hiM).ne'
  exact ((((continuousOn_const.add continuousOn_id).sub continuousOn_const).sub
    continuousOn_const).add (continuousOn_const.mul h)).sub continuousOn_const

private theorem vaccinationLevel_iM_nonneg (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hs : 0 < s) : 0 ≤ vaccinationLevel β γ iM vM s iM := by
  rw [vaccinationLevel_eq, div_self hiM.ne', log_one, mul_zero, add_zero]
  linarith [peakOrbit_le (iM := iM) hβ hγ hs]

private theorem vaccinationBoundary_of_lt (hs : γ / β < s) :
    vaccinationBoundary β γ iM vM s =
      sInf {i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM vM s i} := by
  simp only [vaccinationBoundary, not_le.2 hs, ↓reduceIte]

private theorem vaccinationBoundary_lt_iff (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hvM : 0 ≤ vM) (hs : γ / β < s) {i : ℝ} (hi : 0 < i) :
    vaccinationBoundary β γ iM vM s < i ↔ 0 < vaccinationLevel β γ iM vM s i := by
  have hs0 : 0 < s := (div_pos hγ hβ).trans hs
  have hne : ({i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM vM s i}).Nonempty :=
    ⟨iM, hiM, vaccinationLevel_iM_nonneg hβ hγ hiM hs0⟩
  have hbdd : BddBelow {i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM vM s i} :=
    ⟨0, fun j hj => hj.1.le⟩
  rw [vaccinationBoundary_of_lt hs]
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := exists_lt_of_csInf_lt hne h
    exact lt_of_le_of_lt hj.2 (vaccinationLevel_strictMonoOn hβ hiM hvM s hj.1 hi hji)
  · intro h
    have hc := (continuousOn_vaccinationLevel (β := β) (γ := γ) (vM := vM) hiM s).continuousAt
      (Ioi_mem_nhds hi)
    obtain ⟨j, ⟨hFj, hj0⟩, hji⟩ := ((((hc.eventually (lt_mem_nhds h)).and
      (lt_mem_nhds hi)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio i))).exists
    exact lt_of_le_of_lt (csInf_le hbdd ⟨hj0, hFj.le⟩) hji

private theorem le_vaccinationBoundary_iff (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hvM : 0 ≤ vM) (hs : γ / β < s) {i : ℝ} (hi : 0 < i) :
    i ≤ vaccinationBoundary β γ iM vM s ↔ vaccinationLevel β γ iM vM s i ≤ 0 := by
  rw [← not_lt, vaccinationBoundary_lt_iff hβ hγ hiM hvM hs hi, not_lt]

private theorem vaccinationBoundary_aux (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hvM : 0 < vM) (hs : γ / β < s) :
    ∃ r, 0 < r ∧ vaccinationLevel β γ iM vM s r = 0 ∧ vaccinationBoundary β γ iM vM s = r := by
  have hs0 : 0 < s := (div_pos hγ hβ).trans hs
  set G := vaccinationLevel β γ iM vM s iM with hG
  have hG0 : 0 ≤ G := vaccinationLevel_iM_nonneg hβ hγ hiM hs0
  have hGp : G = iM - peakOrbit β γ iM s := by
    rw [hG, vaccinationLevel_eq, div_self hiM.ne', log_one, mul_zero, add_zero]
  set i₀ := iM * exp (-(β / vM) * (G + 1)) with hi₀
  have hi₀0 : 0 < i₀ := by positivity
  have hi₀le : i₀ ≤ iM := by
    have : exp (-(β / vM) * (G + 1)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 < β / vM := div_pos hβ hvM
      nlinarith)
    nlinarith
  have hlog : log (i₀ / iM) = -(β / vM) * (G + 1) := by
    rw [hi₀, mul_div_cancel_left₀ _ hiM.ne', log_exp]
  have hF₀ : vaccinationLevel β γ iM vM s i₀ < 0 := by
    rw [vaccinationLevel_eq, hlog]
    have e : vM / β * (-(β / vM) * (G + 1)) = -(G + 1) := by field_simp
    rw [e]
    linarith
  have hcont : ContinuousOn (vaccinationLevel β γ iM vM s) (Icc i₀ iM) :=
    (continuousOn_vaccinationLevel hiM s).mono fun x hx => lt_of_lt_of_le hi₀0 hx.1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hi₀le hcont ⟨hF₀.le, hG0⟩
  have hrpos : 0 < r := lt_of_lt_of_le hi₀0 hr.1
  have hmono := vaccinationLevel_strictMonoOn (γ := γ) hβ hiM hvM.le s
  have hset : {i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM vM s i} = Ici r := by
    ext j
    constructor
    · rintro ⟨hj, hFj⟩
      by_contra hlt
      have := hmono hj hrpos (not_le.1 hlt)
      linarith
    · intro hj
      have hj0 : 0 < j := lt_of_lt_of_le hrpos hj
      refine ⟨hj0, ?_⟩
      rcases eq_or_lt_of_le (mem_Ici.1 hj) with h | h
      · rw [← h, hr0]
      · have := hmono hrpos hj0 h
        linarith
  exact ⟨r, hrpos, hr0, by rw [vaccinationBoundary_of_lt hs, hset, csInf_Ici]⟩

/-- **`Γ_B` solves the maximal-vaccination orbit equation.** For `β, γ, i_M, v_M > 0` and
`s > γ / β`, `Γ_B(s)` is positive and is the unique positive solution `i` of
`F(s, i) = s + i - γ/β - i_M + (v_M/β) log (i / i_M) - (γ/β) log (β s / γ) = 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2), equation (3.4). -/
theorem vaccinationBoundary_spec (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hvM : 0 < vM)
    (hs : γ / β < s) :
    0 < vaccinationBoundary β γ iM vM s ∧
      vaccinationLevel β γ iM vM s (vaccinationBoundary β γ iM vM s) = 0 ∧
      ∀ i, 0 < i → vaccinationLevel β γ iM vM s i = 0 → i = vaccinationBoundary β γ iM vM s := by
  obtain ⟨r, hr, hr0, hB⟩ := vaccinationBoundary_aux hβ hγ hiM hvM hs
  rw [hB]
  exact ⟨hr, hr0, fun i hi h => (vaccinationLevel_strictMonoOn (γ := γ) hβ hiM hvM.le s).injOn
    hi hr (h.trans hr0.symm)⟩

/-- **Without vaccination, `Γ_B` is `Γ_A`.** For `v_M = 0`, the vaccination boundary is the
no-effort boundary, truncation at `0` included. -/
theorem vaccinationBoundary_zero : vaccinationBoundary β γ iM 0 = noEffortBoundary β γ iM := by
  funext s
  unfold vaccinationBoundary noEffortBoundary
  split_ifs with h
  · rfl
  · have hset : {i | 0 < i ∧ 0 ≤ vaccinationLevel β γ iM 0 s i} =
        {i | 0 < i ∧ peakOrbit β γ iM s ≤ i} := by
      ext i
      exact and_congr_right fun _ => by
        rw [vaccinationLevel_eq, zero_div, zero_mul, add_zero, sub_nonneg]
    rw [hset]
    rcases le_or_gt (peakOrbit β γ iM s) 0 with hp | hp
    · rw [max_eq_left hp, show {i | 0 < i ∧ peakOrbit β γ iM s ≤ i} = Ioi 0 from
        Set.ext fun i => ⟨fun h => h.1, fun h => ⟨h, hp.trans h.le⟩⟩, csInf_Ioi]
    · rw [max_eq_right hp.le, show {i | 0 < i ∧ peakOrbit β γ iM s ≤ i} =
        Ici (peakOrbit β γ iM s) from
        Set.ext fun i => ⟨fun h => h.2, fun h => ⟨hp.trans_le h, h⟩⟩, csInf_Ici]

/-- **Bounds on `Γ_B`.** For `β, γ, i_M > 0`, `0 ≤ Γ_B(s) ≤ i_M`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2). -/
theorem vaccinationBoundary_mem_Icc (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (s : ℝ) :
    vaccinationBoundary β γ iM vM s ∈ Icc 0 iM := by
  by_cases h : s ≤ γ / β
  · simp only [vaccinationBoundary, h, ↓reduceIte]
    exact ⟨hiM.le, le_rfl⟩
  · have hs0 : 0 < s := (div_pos hγ hβ).trans (not_le.1 h)
    rw [vaccinationBoundary_of_lt (not_le.1 h)]
    exact ⟨le_csInf ⟨iM, hiM, vaccinationLevel_iM_nonneg hβ hγ hiM hs0⟩ fun j hj => hj.1.le,
      csInf_le ⟨0, fun j hj => hj.1.le⟩ ⟨hiM, vaccinationLevel_iM_nonneg hβ hγ hiM hs0⟩⟩

/-- **`Γ_B` is positive.** For `β, γ, i_M, v_M > 0`, `Γ_B(s) > 0` for every `s`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, proof of Theorem 3.5 (2). -/
theorem vaccinationBoundary_pos (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hvM : 0 < vM)
    (s : ℝ) : 0 < vaccinationBoundary β γ iM vM s := by
  by_cases h : s ≤ γ / β
  · simp only [vaccinationBoundary, h, ↓reduceIte]
    exact hiM
  · exact (vaccinationBoundary_spec hβ hγ hiM hvM (not_le.1 h)).1

/-- **`Γ_B` is nonincreasing.** For `β, γ, i_M > 0` and any `v_M`, `Γ_B` is antitone on `ℝ`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, proof of Theorem 3.5 (2). -/
theorem vaccinationBoundary_antitone (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    Antitone (vaccinationBoundary β γ iM vM) := by
  intro s t hst
  by_cases ht : t ≤ γ / β
  · simp only [vaccinationBoundary, ht, hst.trans ht, ↓reduceIte, le_refl]
  · by_cases hs : s ≤ γ / β
    · have := (vaccinationBoundary_mem_Icc (vM := vM) hβ hγ hiM t).2
      simp only [vaccinationBoundary, hs, ↓reduceIte] at this ⊢
      exact this
    · have hs0 : 0 < s := (div_pos hγ hβ).trans (not_le.1 hs)
      rw [vaccinationBoundary_of_lt (not_le.1 hs), vaccinationBoundary_of_lt (not_le.1 ht)]
      refine csInf_le_csInf ⟨0, fun j hj => hj.1.le⟩
        ⟨iM, hiM, vaccinationLevel_iM_nonneg hβ hγ hiM hs0⟩ fun j hj => ⟨hj.1, ?_⟩
      have h1 := hj.2
      rw [vaccinationLevel_eq] at h1 ⊢
      have hp : peakOrbit β γ iM t ≤ peakOrbit β γ iM s :=
        (peakOrbit_strictAntiOn hβ hγ).antitoneOn (mem_Ici.2 (not_le.1 hs).le)
          (mem_Ici.2 (not_le.1 ht).le) hst
      linarith

private theorem continuousAt_vaccinationLevel_left (hβ : 0 < β) (hγ : 0 < γ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (i : ℝ) : ContinuousAt (fun s => vaccinationLevel β γ iM vM s i) s₀ := by
  have h : ContinuousAt (fun s => log (β * s / γ)) s₀ :=
    ((continuousAt_const.mul continuousAt_id).div_const γ).log
      (div_pos (mul_pos hβ hs₀) hγ).ne'
  exact ((((continuousAt_id.add continuousAt_const).sub continuousAt_const).sub
    continuousAt_const).add continuousAt_const).sub (continuousAt_const.mul h)

/-- **`Γ_B` is continuous.** For `β, γ, i_M > 0` and `v_M ≥ 0`, the vaccination boundary is
continuous on `ℝ`; in particular `Γ_B(s) → i_M` as `s ↓ γ / β`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2) and Remark 3.6. -/
theorem continuous_vaccinationBoundary (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hvM : 0 ≤ vM) : Continuous (vaccinationBoundary β γ iM vM) := by
  have hc : 0 < γ / β := div_pos hγ hβ
  rw [continuous_iff_continuousAt]
  intro s₀
  rcases lt_or_ge s₀ (γ / β) with h | h
  · have : vaccinationBoundary β γ iM vM =ᶠ[nhds s₀] fun _ => iM :=
      Filter.mem_of_superset (Iio_mem_nhds h) fun s hs => by
        change vaccinationBoundary β γ iM vM s = iM
        simp only [vaccinationBoundary, (mem_Iio.1 hs).le, ↓reduceIte]
    exact continuousAt_const.congr this.symm
  · have hs₀ : 0 < s₀ := hc.trans_le h
    have hφ := vaccinationBoundary_mem_Icc (vM := vM) hβ hγ hiM s₀
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · exact Filter.Eventually.of_forall fun s =>
          ha0.trans_le (vaccinationBoundary_mem_Icc (vM := vM) hβ hγ hiM s).1
      · set φ := vaccinationBoundary β γ iM vM s₀ with hφdef
        have ha'0 : 0 < (a + φ) / 2 := by linarith
        have ha''0 : 0 < ((a + φ) / 2 + φ) / 2 := by linarith
        have hneg : vaccinationLevel β γ iM vM s₀ ((a + φ) / 2) < 0 := by
          rcases eq_or_lt_of_le h with hs | hs
          · rw [vaccinationLevel_eq, ← hs, peakOrbit_self hβ hγ]
            have hl : log ((a + φ) / 2 / iM) ≤ 0 :=
              log_nonpos (div_pos ha'0 hiM).le ((div_le_one hiM).2 (by linarith [hφ.2]))
            have := mul_le_mul_of_nonneg_left hl (div_nonneg hvM hβ.le)
            rw [mul_zero] at this
            linarith [hφ.2]
          · have h1 := (le_vaccinationBoundary_iff hβ hγ hiM hvM hs ha''0).1 (by linarith)
            have h2 := vaccinationLevel_strictMonoOn (γ := γ) hβ hiM hvM s₀ ha'0 ha''0
              (by linarith)
            linarith
        filter_upwards [(continuousAt_vaccinationLevel_left hβ hγ hs₀ ((a + φ) / 2)).eventually
          (gt_mem_nhds hneg)] with s hs
        by_cases hsc : s ≤ γ / β
        · simp only [vaccinationBoundary, hsc, ↓reduceIte]
          linarith [hφ.2]
        · have := (le_vaccinationBoundary_iff hβ hγ hiM hvM (not_le.1 hsc) ha'0).2 hs.le
          linarith
    · rcases lt_or_ge iM b with hb' | hb'
      · exact Filter.Eventually.of_forall fun s =>
          (vaccinationBoundary_mem_Icc (vM := vM) hβ hγ hiM s).2.trans_lt hb'
      · have hs : γ / β < s₀ := by
          rcases eq_or_lt_of_le h with hs | hs
          · exfalso
            rw [← hs] at hb
            simp only [vaccinationBoundary, le_refl, ↓reduceIte] at hb
            linarith
          · exact hs
        have hb0 : 0 < b := lt_of_le_of_lt hφ.1 hb
        have hpos := (vaccinationBoundary_lt_iff hβ hγ hiM hvM hs hb0).1 hb
        filter_upwards [(continuousAt_vaccinationLevel_left hβ hγ hs₀ b).eventually
          (lt_mem_nhds hpos), Ioi_mem_nhds hs] with s h1 h2
        exact (vaccinationBoundary_lt_iff hβ hγ hiM hvM h2 hb0).2 h1

/-- **`Γ_A ≤ Γ_B`.** For `β, γ, i_M > 0` and `v_M ≥ 0`, vaccination enlarges the safe region:
the no-effort boundary lies below the vaccination boundary.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 and Figure 1. -/
theorem noEffortBoundary_le_vaccinationBoundary (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    (hvM : 0 ≤ vM) (s : ℝ) : noEffortBoundary β γ iM s ≤ vaccinationBoundary β γ iM vM s := by
  by_cases h : s ≤ γ / β
  · simp only [noEffortBoundary, vaccinationBoundary, h, ↓reduceIte, le_refl]
  · have hs0 : 0 < s := (div_pos hγ hβ).trans (not_le.1 h)
    rw [vaccinationBoundary_of_lt (not_le.1 h)]
    simp only [noEffortBoundary, h, ↓reduceIte]
    refine le_csInf ⟨iM, hiM, vaccinationLevel_iM_nonneg hβ hγ hiM hs0⟩ fun j hj =>
      max_le hj.1.le (not_lt.1 fun hlt => ?_)
    have hp := peakOrbit_le (iM := iM) hβ hγ hs0
    have hlog : log (j / iM) ≤ 0 :=
      log_nonpos (div_pos hj.1 hiM).le ((div_le_one hiM).2 (by linarith))
    have h1 := hj.2
    rw [vaccinationLevel_eq] at h1
    have := mul_le_mul_of_nonneg_left hlog (div_nonneg hvM hβ.le)
    rw [mul_zero] at this
    linarith

private theorem le_peakOrbit_iff (hβ : 0 < β) (hγ : 0 < γ) {s i : ℝ} (hs : 0 < s) :
    i ≤ peakOrbit β γ iM s ↔
      firstIntegral (γ / β) 0 s i ≤ firstIntegral (γ / β) 0 (γ / β) iM := by
  rw [peakOrbit_eq hβ hγ hs, firstIntegral, firstIntegral]
  constructor <;> intro h <;> linarith

private theorem vaccinationLevel_eq_firstIntegral (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM)
    {s i : ℝ} (hs : 0 < s) (hi : 0 < i) :
    vaccinationLevel β γ iM vM s i =
      firstIntegral (γ / β) (vM / β) s i - firstIntegral (γ / β) (vM / β) (γ / β) iM := by
  rw [vaccinationLevel, firstIntegral, firstIntegral, log_rate hβ hγ hs, log_div hi.ne' hiM.ne']
  ring

end Curves

/-! ### Trajectories -/

section Trajectories

private theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (h : ∀ x ∈ Ico a b, f' x ≤ 0) : f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary (B := fun _ => f a) (B' := fun _ => 0) hf hf' le_rfl
    continuousOn_const (fun x _ => hasDerivWithinAt_const x _ (f a)) h ⟨hab, le_rfl⟩

private theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (h : ∀ x ∈ Ico a b, 0 ≤ f' x) : f a ≤ f b := by
  have := le_of_deriv_nonpos (f := fun x => -f x) (f' := fun x => -f' x) hab hf.neg
    (fun x hx => (hf' x hx).neg) fun x hx => neg_nonpos.2 (h x hx)
  linarith

private theorem eq_zero_of_linear {y a : ℝ → ℝ} {T M : ℝ} (hy : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (a t * y t) (Ici t) t)
    (ha : ∀ t ∈ Ico 0 T, |a t| ≤ M) (h0 : y 0 = 0) : ∀ t ∈ Icc 0 T, y t = 0 := by
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := M) (ε := 0) hy hd
    (by simp [h0]) (fun x hx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
      exact mul_le_mul_of_nonneg_right (ha x hx) (abs_nonneg _)) t ht
  rw [gronwallBound_ε0_δ0] at this
  exact norm_le_zero_iff.1 this

private theorem pos_of_linear {y a : ℝ → ℝ} {T M : ℝ} (hy : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (a t * y t) (Ici t) t)
    (ha : ∀ t ∈ Ico 0 T, |a t| ≤ M) (h0 : 0 < y 0) : ∀ t ∈ Icc 0 T, 0 < y t := by
  intro t ht
  have hB : ∀ x, HasDerivAt (fun x => y 0 * exp (-(|M| + 1) * x))
      (y 0 * (exp (-(|M| + 1) * x) * (-(|M| + 1) * 1))) x := fun x =>
    (((hasDerivAt_id' x).const_mul (-(|M| + 1))).exp).const_mul (y 0)
  have key := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun x => y 0 * exp (-(|M| + 1) * x))
    (f' := fun x => y 0 * (exp (-(|M| + 1) * x) * (-(|M| + 1) * 1)))
    (B := y) (B' := fun x => a x * y x) (by fun_prop) (fun x _ => (hB x).hasDerivWithinAt)
    (by simp) hy hd (fun x hx hxy => by
      have hyx : y x = y 0 * exp (-(|M| + 1) * x) := hxy.symm
      have hp : 0 < y 0 * exp (-(|M| + 1) * x) := by positivity
      have hax : -(|M| + 1) < a x := by
        have := neg_abs_le (a x)
        have := ha x hx
        have := le_abs_self M
        linarith
      have := mul_lt_mul_of_pos_right hax hp
      rw [hyx]
      linarith) ht
  exact lt_of_lt_of_le (by positivity) key

private theorem abs_coeff_le {x y z X Y Z : ℝ} (hx : x ∈ Icc 0 X) (hy : |y| ≤ Y)
    (hz : z ∈ Icc 0 Z) : |-(x * y) - z| ≤ X * Y + Z := by
  have h := abs_le.1 hy
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2, hz.1, hz.2, mul_le_mul_of_nonneg_left h.2 hx.1,
    mul_le_mul_of_nonneg_left h.1 hx.1, mul_le_mul_of_nonneg_right hx.2 hY]

private theorem abs_coeff_le' {x y X Y : ℝ} (γ : ℝ) (hx : x ∈ Icc 0 X) (hy : |y| ≤ Y) :
    |x * y - γ| ≤ X * Y + |γ| := by
  have h := abs_le.1 hy
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2, mul_le_mul_of_nonneg_left h.2 hx.1,
    mul_le_mul_of_nonneg_left h.1 hx.1, mul_le_mul_of_nonneg_right hx.2 hY, neg_abs_le γ,
    le_abs_self γ]

/-- Signs on `[0, T]` of a solution of the controlled system with controls in `[0, B] × [0, V]`:
each of `s`, `i` stays `0` if it starts at `0` and stays positive if it starts positive. -/
private theorem local_signs {γ T B V : ℝ} {b v s i : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 T)) (hi : ContinuousOn i (Icc 0 T))
    (hds : ∀ t ∈ Ico 0 T, HasDerivWithinAt s (-(b t * s t * i t) - v t * s t) (Ici t) t)
    (hdi : ∀ t ∈ Ico 0 T, HasDerivWithinAt i (b t * s t * i t - γ * i t) (Ici t) t)
    (hctrl : ∀ t ∈ Ico 0 T, b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) :
    (s 0 = 0 → ∀ t ∈ Icc 0 T, s t = 0) ∧ (0 < s 0 → ∀ t ∈ Icc 0 T, 0 < s t) ∧
      (i 0 = 0 → ∀ t ∈ Icc 0 T, i t = 0) ∧ (0 < i 0 → ∀ t ∈ Icc 0 T, 0 < i t) := by
  obtain ⟨Cs, hCs⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨Ci, hCi⟩ := isCompact_Icc.exists_bound_of_continuousOn hi
  have hds' : ∀ t ∈ Ico 0 T, HasDerivWithinAt s ((-(b t * i t) - v t) * s t) (Ici t) t :=
    fun t ht => (hds t ht).congr_deriv (by ring)
  have hdi' : ∀ t ∈ Ico 0 T, HasDerivWithinAt i ((b t * s t - γ) * i t) (Ici t) t :=
    fun t ht => (hdi t ht).congr_deriv (by ring)
  have has : ∀ t ∈ Ico 0 T, |-(b t * i t) - v t| ≤ B * Ci + V := fun t ht =>
    abs_coeff_le (hctrl t ht).1 (by simpa using hCi t (Ico_subset_Icc_self ht)) (hctrl t ht).2
  have hai : ∀ t ∈ Ico 0 T, |b t * s t - γ| ≤ B * Cs + |γ| := fun t ht =>
    abs_coeff_le' γ (hctrl t ht).1 (by simpa using hCs t (Ico_subset_Icc_self ht))
  exact ⟨eq_zero_of_linear hs hds' has, pos_of_linear hs hds' has, eq_zero_of_linear hi hdi' hai,
    pos_of_linear hi hdi' hai⟩

/-- On `[0, T]`, a solution of the controlled system with controls in `[0, B] × [0, V]` (and
`γ ≥ 0`) that starts with `s, i ≥ 0` keeps `s, i ≥ 0` and `s + i ≤ s(0) + i(0)`. -/
private theorem local_invariant {γ T B V : ℝ} {b v s i : ℝ → ℝ} (hγ : 0 ≤ γ)
    (hs : ContinuousOn s (Icc 0 T)) (hi : ContinuousOn i (Icc 0 T))
    (hds : ∀ t ∈ Ico 0 T, HasDerivWithinAt s (-(b t * s t * i t) - v t * s t) (Ici t) t)
    (hdi : ∀ t ∈ Ico 0 T, HasDerivWithinAt i (b t * s t * i t - γ * i t) (Ici t) t)
    (hctrl : ∀ t ∈ Ico 0 T, b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (hs0 : 0 ≤ s 0) (hi0 : 0 ≤ i 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ 0 ≤ i t ∧ s t + i t ≤ s 0 + i 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := local_signs hs hi hds hdi hctrl
  have hsn : ∀ t ∈ Icc 0 T, 0 ≤ s t := fun t ht => by
    rcases hs0.eq_or_lt with h | h
    · exact (h1 h.symm t ht).ge
    · exact (h2 h t ht).le
  have hin : ∀ t ∈ Icc 0 T, 0 ≤ i t := fun t ht => by
    rcases hi0.eq_or_lt with h | h
    · exact (h3 h.symm t ht).ge
    · exact (h4 h t ht).le
  intro t ht
  refine ⟨hsn t ht, hin t ht, ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  exact le_of_deriv_nonpos (f := fun τ => s τ + i τ) ht.1 ((hs.mono hsub).add (hi.mono hsub))
    (fun x hx => ((hds x ⟨hx.1, hx.2.trans_le ht.2⟩).add (hdi x ⟨hx.1, hx.2.trans_le ht.2⟩)))
    fun x hx => by
      have hx' : x ∈ Ico 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
      have := hsn x (Ico_subset_Icc_self hx')
      have := hin x (Ico_subset_Icc_self hx')
      have := (hctrl x hx').2.1
      nlinarith [mul_nonneg (hctrl x hx').2.1 (hsn x (Ico_subset_Icc_self hx'))]

namespace IsTrajectory

variable {γ B V : ℝ} {b v s i : ℝ → ℝ}

private theorem restrict (h : IsTrajectory γ b v s i) (T : ℝ) :
    ContinuousOn s (Icc 0 T) ∧ ContinuousOn i (Icc 0 T) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt s (-(b t * s t * i t) - v t * s t) (Ici t) t) ∧
      ∀ t ∈ Ico 0 T, HasDerivWithinAt i (b t * s t * i t - γ * i t) (Ici t) t :=
  ⟨h.continuousOn_susceptible.mono Icc_subset_Ici_self,
    h.continuousOn_infected.mono Icc_subset_Ici_self,
    fun t ht => h.hasDerivWithinAt_susceptible t ht.1,
    fun t ht => h.hasDerivWithinAt_infected t ht.1⟩

private theorem signs (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) {t : ℝ} (ht : 0 ≤ t) :
    (s 0 = 0 → s t = 0) ∧ (0 < s 0 → 0 < s t) ∧ (i 0 = 0 → i t = 0) ∧ (0 < i 0 → 0 < i t) := by
  obtain ⟨hs, hi, hds, hdi⟩ := h.restrict t
  obtain ⟨h1, h2, h3, h4⟩ := local_signs hs hi hds hdi fun τ hτ => hctrl τ hτ.1
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  exact ⟨fun h0 => h1 h0 t htt, fun h0 => h2 h0 t htt, fun h0 => h3 h0 t htt,
    fun h0 => h4 h0 t htt⟩

/-- **Forward invariance of the triangle.** Let `γ ≥ 0`, and let `(s, i)` be a trajectory of the
controlled SIR model with `b(t) ∈ [0, B]` and `v(t) ∈ [0, V]` for `t ≥ 0`. If `(s(0), i(0)) ∈ 𝕋`,
then `(s(t), i(t)) ∈ 𝕋` for every `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Remark 2.2. -/
theorem mem_triangle (h : IsTrajectory γ b v s i) (hγ : 0 ≤ γ)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (h0 : (s 0, i 0) ∈ triangle) {t : ℝ}
    (ht : 0 ≤ t) : (s t, i t) ∈ triangle := by
  obtain ⟨hs, hi, hds, hdi⟩ := h.restrict t
  obtain ⟨h1, h2, h3⟩ := local_invariant hγ hs hi hds hdi (fun τ hτ => hctrl τ hτ.1) h0.1 h0.2.1
    t ⟨ht, le_rfl⟩
  exact ⟨h1, h2, h3.trans h0.2.2⟩

private theorem nonneg (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (hs0 : 0 ≤ s 0) (hi0 : 0 ≤ i 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s t ∧ 0 ≤ i t := by
  obtain ⟨h1, h2, h3, h4⟩ := h.signs hctrl ht
  refine ⟨?_, ?_⟩
  · rcases hs0.eq_or_lt with h | h
    · exact (h1 h.symm).ge
    · exact (h2 h).le
  · rcases hi0.eq_or_lt with h | h
    · exact (h3 h.symm).ge
    · exact (h4 h).le

private theorem antitoneOn_susceptible (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (hs0 : 0 ≤ s 0) (hi0 : 0 ≤ i 0) :
    AntitoneOn s (Ici 0) := by
  intro a ha c hc hac
  exact le_of_deriv_nonpos hac (h.continuousOn_susceptible.mono fun x hx =>
      mem_Ici.2 ((mem_Ici.1 ha).trans hx.1))
    (fun x hx => h.hasDerivWithinAt_susceptible x ((mem_Ici.1 ha).trans hx.1)) fun x hx => by
      have hx0 : 0 ≤ x := (mem_Ici.1 ha).trans hx.1
      obtain ⟨hsx, hix⟩ := h.nonneg hctrl hs0 hi0 hx0
      have := hctrl x hx0
      nlinarith [mul_nonneg (mul_nonneg this.1.1 hsx) hix, mul_nonneg this.2.1 hsx]

private theorem exists_eq (h : IsTrajectory γ b v s i) {c t : ℝ} (ht : 0 ≤ t) (h1 : s t ≤ c)
    (h2 : c ≤ s 0) : ∃ t₁ ∈ Icc 0 t, s t₁ = c :=
  intermediate_value_Icc' ht (h.continuousOn_susceptible.mono Icc_subset_Ici_self) ⟨h1, h2⟩

/-- Once `s ≤ c` with `c b ≤ γ`, the infected fraction does not increase. -/
private theorem infected_le_of_le (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (hs0 : 0 ≤ s 0) (hi0 : 0 ≤ i 0)
    {c a t : ℝ} (hbc : ∀ τ, 0 ≤ τ → c * b τ ≤ γ) (ha : 0 ≤ a) (hat : a ≤ t) (hsc : s a ≤ c) :
    i t ≤ i a := by
  have hanti := h.antitoneOn_susceptible hctrl hs0 hi0
  exact le_of_deriv_nonpos hat (h.continuousOn_infected.mono fun x hx => mem_Ici.2 (ha.trans hx.1))
    (fun x hx => h.hasDerivWithinAt_infected x (ha.trans hx.1)) fun x hx => by
      have hx0 : 0 ≤ x := ha.trans hx.1
      have hsx : s x ≤ c := (hanti (mem_Ici.2 ha) (mem_Ici.2 hx0) hx.1).trans hsc
      obtain ⟨-, hix⟩ := h.nonneg hctrl hs0 hi0 hx0
      have hb := (hctrl x hx0).1
      have h1 := hbc x hx0
      have h2 := mul_le_mul_of_nonneg_left hsx hb.1
      have h3 : 0 ≤ γ - b x * s x := by linarith
      nlinarith [mul_nonneg h3 hix]

private theorem hasDerivWithinAt_firstIntegral (h : IsTrajectory γ b v s i) (c w : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hs : 0 < s t) (hi : 0 < i t) :
    HasDerivWithinAt (fun τ => firstIntegral c w (s τ) (i τ))
      (v t * (c - s t) + i t * (c * b t - γ) + w * (b t * s t - γ)) (Ici t) t := by
  have h1 := h.hasDerivWithinAt_susceptible t ht
  have h2 := h.hasDerivWithinAt_infected t ht
  have := ((h1.add h2).add ((h2.log hi.ne').const_mul w)).sub ((h1.log hs.ne').const_mul c)
  unfold firstIntegral
  convert this using 1
  field_simp
  ring

private theorem continuousOn_firstIntegral (h : IsTrajectory γ b v s i) (c w : ℝ) {S : Set ℝ}
    (hS : S ⊆ Ici 0) (hs : ∀ t ∈ S, 0 < s t) (hi : ∀ t ∈ S, 0 < i t) :
    ContinuousOn (fun τ => firstIntegral c w (s τ) (i τ)) S := by
  have hcs := h.continuousOn_susceptible.mono hS
  have hci := h.continuousOn_infected.mono hS
  unfold firstIntegral
  exact ((hcs.add hci).add (continuousOn_const.mul (hci.log fun t ht => (hi t ht).ne'))).sub
    (continuousOn_const.mul (hcs.log fun t ht => (hs t ht).ne'))

/-- **Conservation law for constant controls.** Along a trajectory with constant transmission
rate `b₀ ≠ 0` and constant vaccination rate `v₀`, if `s, i > 0` on `[0, t]`, then
`s + i + (v₀/b₀) log i - (γ/b₀) log s` takes the same value at `t` as at `0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 2.1 (4), equation (2.3). -/
theorem firstIntegral_const_eq {b₀ v₀ : ℝ} (h : IsTrajectory γ (fun _ => b₀) (fun _ => v₀) s i)
    (hb₀ : b₀ ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hs : ∀ τ ∈ Icc 0 t, 0 < s τ)
    (hi : ∀ τ ∈ Icc 0 t, 0 < i τ) :
    firstIntegral (γ / b₀) (v₀ / b₀) (s t) (i t) =
      firstIntegral (γ / b₀) (v₀ / b₀) (s 0) (i 0) := by
  have hc := h.continuousOn_firstIntegral (γ / b₀) (v₀ / b₀) (S := Icc 0 t)
    (fun x hx => mem_Ici.2 hx.1) hs hi
  have hd : ∀ x ∈ Ico 0 t,
      HasDerivWithinAt (fun τ => firstIntegral (γ / b₀) (v₀ / b₀) (s τ) (i τ)) 0 (Ici x) x :=
    fun x hx => by
    have := h.hasDerivWithinAt_firstIntegral (γ / b₀) (v₀ / b₀) hx.1
      (hs x (Ico_subset_Icc_self hx)) (hi x (Ico_subset_Icc_self hx))
    convert this using 1
    field_simp
    ring
  exact le_antisymm (le_of_deriv_nonpos ht hc hd fun _ _ => le_rfl)
    (le_of_deriv_nonneg ht hc hd fun _ _ => le_rfl)

/-- Comparison below a level set: if `c b ≤ γ`, the first integral `s + i + w log i - c log s`
does not increase while `s ≥ c`, and it starts at most at its value at `(c, i_M)`, then
`i ≤ i_M` forever. -/
private theorem infected_le_of_firstIntegral_le (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) {c w iM : ℝ} (hc : 0 < c)
    (hw : 0 ≤ w) (hiM : 0 < iM) (hbc : ∀ t, 0 ≤ t → c * b t ≤ γ)
    (hD : ∀ t, 0 ≤ t → c ≤ s t → v t * (c - s t) + i t * (c * b t - γ) + w * (b t * s t - γ) ≤ 0)
    (hs0 : c < s 0) (hi0 : 0 < i 0)
    (h0 : firstIntegral c w (s 0) (i 0) ≤ firstIntegral c w c iM) {t : ℝ} (ht : 0 ≤ t) :
    i t ≤ iM := by
  have hanti := h.antitoneOn_susceptible hctrl (hc.trans hs0).le hi0.le
  have hipos : ∀ τ, 0 ≤ τ → 0 < i τ := fun τ hτ => (h.signs hctrl hτ).2.2.2 hi0
  have step : ∀ τ, 0 ≤ τ → c ≤ s τ → i τ ≤ iM := by
    intro τ hτ hcτ
    have hsx : ∀ x ∈ Icc 0 τ, c ≤ s x := fun x hx =>
      hcτ.trans (hanti (mem_Ici.2 hx.1) (mem_Ici.2 hτ) hx.2)
    have hK := le_of_deriv_nonpos hτ
      (h.continuousOn_firstIntegral c w (fun x hx => mem_Ici.2 hx.1)
        (fun x hx => hc.trans_le (hsx x hx)) fun x hx => hipos x hx.1)
      (fun x hx => h.hasDerivWithinAt_firstIntegral c w hx.1
        (hc.trans_le (hsx x (Ico_subset_Icc_self hx))) (hipos x hx.1))
      fun x hx => hD x hx.1 (hsx x (Ico_subset_Icc_self hx))
    have hsτ : 0 < s τ := hc.trans_le hcτ
    have hlog : c * (log (s τ) - log c) ≤ s τ - c := by
      have h1 := log_le_sub_one_of_pos (div_pos hsτ hc)
      rw [log_div hsτ.ne' hc.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have e : c * (s τ / c - 1) = s τ - c := by field_simp
      linarith
    by_contra hgt
    have hl := log_lt_log hiM (not_le.1 hgt)
    have := mul_le_mul_of_nonneg_left hl.le hw
    simp only [firstIntegral] at h0 hK
    linarith [not_le.1 hgt]
  by_cases hct : c ≤ s t
  · exact step t ht hct
  · obtain ⟨t₁, ht₁, e⟩ := h.exists_eq ht (not_le.1 hct).le hs0.le
    exact (h.infected_le_of_le hctrl (hc.trans hs0).le hi0.le hbc ht₁.1 ht₁.2 e.le).trans
      (step t₁ ht₁.1 e.ge)

/-- Comparison above a level set: if `c b ≥ γ > 0`, the first integral does not decrease while
`s ≥ c`, and it starts above its value at `(c, i_M)` with `s(0) > c`, then `i` exceeds `i_M`
when `s` reaches `c`. -/
private theorem exists_lt_of_lt_firstIntegral (h : IsTrajectory γ b v s i)
    (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 B ∧ v t ∈ Icc 0 V) (hγ : 0 < γ) {c w iM : ℝ}
    (hc : 0 < c) (hw : 0 ≤ w) (hbc : ∀ t, 0 ≤ t → γ ≤ c * b t)
    (hD : ∀ t, 0 ≤ t → c ≤ s t → 0 ≤ v t * (c - s t) + i t * (c * b t - γ) + w * (b t * s t - γ))
    (hs0 : c < s 0) (hi0 : 0 < i 0)
    (h0 : firstIntegral c w c iM < firstIntegral c w (s 0) (i 0)) : ∃ t, 0 ≤ t ∧ iM < i t := by
  have hanti := h.antitoneOn_susceptible hctrl (hc.trans hs0).le hi0.le
  have hipos : ∀ τ, 0 ≤ τ → 0 < i τ := fun τ hτ => (h.signs hctrl hτ).2.2.2 hi0
  have hreach : ∃ t₂, 0 ≤ t₂ ∧ s t₂ ≤ c := by
    by_contra hno
    have hgt : ∀ τ, 0 ≤ τ → c < s τ := fun τ hτ => not_le.1 fun hle => hno ⟨τ, hτ, hle⟩
    have hbs : ∀ τ, 0 ≤ τ → γ ≤ b τ * s τ := fun τ hτ => by
      have := mul_le_mul_of_nonneg_left (hgt τ hτ).le (hctrl τ hτ).1.1
      linarith [hbc τ hτ]
    have hiup : ∀ τ, 0 ≤ τ → i 0 ≤ i τ := fun τ hτ =>
      le_of_deriv_nonneg hτ (h.continuousOn_infected.mono Icc_subset_Ici_self)
        (fun x hx => h.hasDerivWithinAt_infected x hx.1) fun x hx => by
          have := hbs x hx.1
          have := hipos x hx.1
          nlinarith [mul_nonneg (sub_nonneg.2 (hbs x hx.1)) (hipos x hx.1).le]
    set T := s 0 / (γ * i 0) with hT
    have hT0 : 0 ≤ T := div_nonneg (hc.trans hs0).le (mul_pos hγ hi0).le
    have hBd : ∀ x, HasDerivAt (fun τ => s 0 - γ * i 0 * τ) (-(γ * i 0)) x := fun x => by
      simpa using ((hasDerivAt_id' x).const_mul (γ * i 0)).const_sub (s 0)
    have hsT := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := T)
      (B := fun τ => s 0 - γ * i 0 * τ) (B' := fun _ => -(γ * i 0))
      (h.continuousOn_susceptible.mono Icc_subset_Ici_self)
      (fun x hx => h.hasDerivWithinAt_susceptible x hx.1) (by simp) (by fun_prop)
      (fun x _ => (hBd x).hasDerivWithinAt) (fun x hx => by
        have h1 := hbs x hx.1
        have h2 := hiup x hx.1
        have h3 := (hctrl x hx.1).2.1
        have h4 := (hgt x hx.1).le
        nlinarith [mul_le_mul_of_nonneg_right h1 (hipos x hx.1).le,
          mul_le_mul_of_nonneg_left h2 hγ.le, mul_nonneg h3 (hc.le.trans h4)])
      ⟨hT0, le_rfl⟩
    have e : γ * i 0 * T = s 0 := by
      rw [hT]
      field_simp
    have := hgt T hT0
    linarith
  obtain ⟨t₂, ht₂, hst₂⟩ := hreach
  obtain ⟨t₁, ht₁, e⟩ := h.exists_eq ht₂ hst₂ hs0.le
  have hsx : ∀ x ∈ Icc 0 t₁, c ≤ s x := fun x hx =>
    e.ge.trans (hanti (mem_Ici.2 hx.1) (mem_Ici.2 ht₁.1) hx.2)
  have hK := le_of_deriv_nonneg ht₁.1
    (h.continuousOn_firstIntegral c w (fun x hx => mem_Ici.2 hx.1)
      (fun x hx => hc.trans_le (hsx x hx)) fun x hx => hipos x hx.1)
    (fun x hx => h.hasDerivWithinAt_firstIntegral c w hx.1
      (hc.trans_le (hsx x (Ico_subset_Icc_self hx))) (hipos x hx.1))
    fun x hx => hD x hx.1 (hsx x (Ico_subset_Icc_self hx))
  refine ⟨t₁, ht₁.1, not_le.1 fun hle => ?_⟩
  have hl := log_le_log (hipos t₁ ht₁.1) hle
  have := mul_le_mul_of_nonneg_left hl hw
  simp only [firstIntegral] at h0 hK
  rw [e] at hK
  linarith

end IsTrajectory

/-- **Trajectories for constant controls.** For `γ ≥ 0`, constant rates `b₀, v₀ ≥ 0` and initial
values `s₀, i₀ ≥ 0`, the controlled SIR model with `b ≡ b₀` and `v ≡ v₀` has a trajectory
`(s, i)` with `(s(0), i(0)) = (s₀, i₀)`, with two-sided derivatives at every `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 2.1. -/
theorem exists_isTrajectory_const {γ b₀ v₀ s₀ i₀ : ℝ} (hγ : 0 ≤ γ) (hb : 0 ≤ b₀) (hv : 0 ≤ v₀)
    (hs : 0 ≤ s₀) (hi : 0 ≤ i₀) :
    ∃ s i : ℝ → ℝ, IsTrajectory γ (fun _ => b₀) (fun _ => v₀) s i ∧ s 0 = s₀ ∧ i 0 = i₀ := by
  let g : ℝ × ℝ → ℝ × ℝ := fun x => (-(b₀ * x.1 * x.2) - v₀ * x.1, b₀ * x.1 * x.2 - γ * x.2)
  have hg : ContDiff ℝ 1 g := by fun_prop
  obtain ⟨J, x, hx0, hJo, h0J, hJc, hxd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (fun p => g p.2) 0 (s₀, i₀) isOpen_univ trivial
      (hg.continuous.comp continuous_snd).continuousOn fun p _ => by
        obtain ⟨C, hC⟩ := (hg.contDiffOn (s := Metric.closedBall p.2 1)).exists_lipschitzOnWith
          one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
        exact ⟨C, univ ×ˢ Metric.closedBall p.2 1,
          prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds _ one_pos), by
            rintro t y z ⟨⟨-, hy⟩, -⟩ ⟨⟨-, hz⟩, -⟩
            exact hC.dist_le_mul y hy z hz⟩
  have hd : ∀ t ∈ J, HasDerivAt (fun τ => (x τ).1) (-(b₀ * (x t).1 * (x t).2) - v₀ * (x t).1) t ∧
      HasDerivAt (fun τ => (x τ).2) (b₀ * (x t).1 * (x t).2 - γ * (x t).2) t :=
    fun t ht => ⟨(hxd t ht).2.fst, (hxd t ht).2.snd⟩
  have hinv : ∀ T ∈ J, 0 ≤ T → 0 ≤ (x T).1 ∧ 0 ≤ (x T).2 ∧ (x T).1 + (x T).2 ≤ s₀ + i₀ := by
    intro T hT hT0
    have hJ : Icc 0 T ⊆ J := hJc 0 h0J T hT
    have := local_invariant (B := b₀) (V := v₀) (b := fun _ => b₀) (v := fun _ => v₀) hγ
      (s := fun τ => (x τ).1) (i := fun τ => (x τ).2)
      (fun τ hτ => (hd τ (hJ hτ)).1.continuousAt.continuousWithinAt)
      (fun τ hτ => (hd τ (hJ hτ)).2.continuousAt.continuousWithinAt)
      (fun τ hτ => (hd τ (hJ (Ico_subset_Icc_self hτ))).1.hasDerivWithinAt)
      (fun τ hτ => (hd τ (hJ (Ico_subset_Icc_self hτ))).2.hasDerivWithinAt)
      (fun _ _ => ⟨⟨hb, le_rfl⟩, ⟨hv, le_rfl⟩⟩) (by simp [hx0, hs]) (by simp [hx0, hi])
      T ⟨hT0, le_rfl⟩
    simpa [hx0] using this
  have hK0 : IsCompact {y : ℝ × ℝ | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ s₀ + i₀} := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (s₀ + i₀, s₀ + i₀))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
        continuous_snd).inter (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
      fun y hy => ⟨⟨hy.1, hy.2.1⟩, ⟨by linarith [hy.2.1, hy.2.2], by linarith [hy.1, hy.2.2]⟩⟩
  have hglobal : Ici 0 ⊆ J := by
    intro T hT0
    by_contra hTJ
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit
      (Icc 0 T ×ˢ {y : ℝ × ℝ | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ s₀ + i₀})
      (isCompact_Icc.prod hK0) (subset_univ _)
    have htJ : max c 0 ∈ J := by
      rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    have ht0 : 0 ≤ max c 0 := le_max_right _ _
    have htT : max c 0 ≤ T := by
      by_contra h
      exact hTJ (hJc 0 h0J _ htJ ⟨hT0, (not_le.1 h).le⟩)
    exact hc _ htJ (le_max_left _ _) ⟨⟨ht0, htT⟩, hinv _ htJ ht0⟩
  refine ⟨fun t => (x t).1, fun t => (x t).2,
    ⟨fun t ht => (hd t (hglobal ht)).1.continuousAt.continuousWithinAt,
      fun t ht => (hd t (hglobal ht)).2.continuousAt.continuousWithinAt,
      fun t ht => (hd t (hglobal ht)).1.hasDerivWithinAt,
      fun t ht => (hd t (hglobal ht)).2.hasDerivWithinAt⟩, by simp [hx0], by simp [hx0]⟩

end Trajectories

/-! ### The viability theorem -/

section Viability

variable {β βmin γ iM vM V : ℝ} {b v s i : ℝ → ℝ}

namespace IsTrajectory

/-- **No admissible control leaves the no-effort region.** Let `β, γ, i_M > 0`, and let `(s, i)`
be a trajectory of the controlled SIR model with `b(t) ∈ [0, β]` and `v(t) ∈ [0, V]` for
`t ≥ 0` (vaccination at any bounded rate, transmission reduced or not). If `(s(0), i(0)) ∈ 𝕋` and
`i(0) ≤ Γ_A(s(0))`, then `i(t) ≤ i_M` for every `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1). -/
theorem infected_le_of_le_noEffortBoundary (h : IsTrajectory γ b v s i) (hβ : 0 < β)
    (hγ : 0 < γ) (hiM : 0 < iM) (hctrl : ∀ t, 0 ≤ t → b t ∈ Icc 0 β ∧ v t ∈ Icc 0 V)
    (h0 : (s 0, i 0) ∈ triangle) (hle : i 0 ≤ noEffortBoundary β γ iM (s 0)) {t : ℝ}
    (ht : 0 ≤ t) : i t ≤ iM := by
  have hc : 0 < γ / β := div_pos hγ hβ
  have hbc : ∀ τ, 0 ≤ τ → γ / β * b τ ≤ γ := fun τ hτ => by
    calc γ / β * b τ ≤ γ / β * β := mul_le_mul_of_nonneg_left (hctrl τ hτ).1.2 hc.le
      _ = γ := div_mul_cancel₀ γ hβ.ne'
  rcases h0.2.1.eq_or_lt with hi0 | hi0
  · rw [(h.signs hctrl ht).2.2.1 hi0.symm]
    exact hiM.le
  · by_cases hs0 : s 0 ≤ γ / β
    · have h1 := h.infected_le_of_le hctrl h0.1 h0.2.1 hbc le_rfl ht hs0
      simp only [noEffortBoundary, hs0, ↓reduceIte] at hle
      linarith
    · have hs0' : γ / β < s 0 := not_le.1 hs0
      simp only [noEffortBoundary, hs0, ↓reduceIte] at hle
      have hle' : i 0 ≤ peakOrbit β γ iM (s 0) :=
        (le_max_iff.1 hle).resolve_left (not_le.2 hi0)
      refine h.infected_le_of_firstIntegral_le hctrl hc le_rfl hiM hbc (fun τ hτ hcτ => ?_)
        hs0' hi0 ((le_peakOrbit_iff hβ hγ (hc.trans hs0')).1 hle') ht
      obtain ⟨-, hiτ⟩ := h.nonneg hctrl h0.1 h0.2.1 hτ
      have h1 := mul_le_mul_of_nonneg_left (sub_nonpos.2 hcτ) (hctrl τ hτ).2.1
      have h2 := mul_le_mul_of_nonneg_left (sub_nonpos.2 (hbc τ hτ)) hiτ
      simp only [mul_zero] at h1 h2
      linarith

/-- **Outside the no-effort region the uncontrolled epidemic overflows.** Let `β, γ, i_M > 0`,
and let `(s, i)` be a trajectory of the uncontrolled SIR model (`b ≡ β`, `v ≡ 0`). If
`i(0) > Γ_A(s(0))`, then `i(t) > i_M` for some `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1). -/
theorem exists_lt_of_noEffortBoundary_lt (h : IsTrajectory γ (fun _ => β) (fun _ => 0) s i)
    (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hlt : noEffortBoundary β γ iM (s 0) < i 0) :
    ∃ t, 0 ≤ t ∧ iM < i t := by
  have hc : 0 < γ / β := div_pos hγ hβ
  have hctrl : ∀ t : ℝ, 0 ≤ t →
      (fun _ => β) t ∈ Icc 0 β ∧ (fun _ => (0 : ℝ)) t ∈ Icc (0 : ℝ) 0 :=
    fun _ _ => ⟨⟨hβ.le, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  have hi0 : 0 < i 0 := lt_of_le_of_lt (noEffortBoundary_mem_Icc hβ hγ hiM.le _).1 hlt
  by_cases hs0 : s 0 ≤ γ / β
  · simp only [noEffortBoundary, hs0, ↓reduceIte] at hlt
    exact ⟨0, le_rfl, hlt⟩
  · have hs0' : γ / β < s 0 := not_le.1 hs0
    simp only [noEffortBoundary, hs0, ↓reduceIte] at hlt
    have hK : firstIntegral (γ / β) 0 (γ / β) iM < firstIntegral (γ / β) 0 (s 0) (i 0) := by
      rw [← not_le, ← le_peakOrbit_iff hβ hγ (hc.trans hs0')]
      exact not_le.2 (max_lt_iff.1 hlt).2
    exact h.exists_lt_of_lt_firstIntegral hctrl hγ hc le_rfl
      (fun _ _ => (div_mul_cancel₀ γ hβ.ne').ge)
      (fun _ _ _ => by simp only [div_mul_cancel₀ γ hβ.ne', sub_self, mul_zero, zero_mul,
        add_zero, le_refl]) hs0' hi0 hK

/-- **Outside `{i ≤ Φ_B}` every lockdown fails.** Let `0 < β_* ≤ β` and `γ, i_M > 0`, and let
`(s, i)` be a trajectory of the lockdown model (`v ≡ 0`) with `b(t) ∈ [β_*, β]` for `t ≥ 0` and
`(s(0), i(0)) ∈ 𝕋`. If `i(0) > Φ_B(s(0))`, then `i(t) > i_M` for some `t ≥ 0`.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem exists_lt_of_lockdownBoundary_lt (h : IsTrajectory γ b (fun _ => 0) s i)
    (hβmin : 0 < βmin) (hγ : 0 < γ) (hiM : 0 < iM)
    (hctrl : IsLockdownControl βmin β b) (h0 : (s 0, i 0) ∈ triangle)
    (hlt : lockdownBoundary βmin γ iM (s 0) < i 0) : ∃ t, 0 ≤ t ∧ iM < i t := by
  rw [lockdownBoundary_eq_noEffortBoundary hβmin hγ hiM] at hlt
  have hc : 0 < γ / βmin := div_pos hγ hβmin
  have hctrl' : ∀ t : ℝ, 0 ≤ t → b t ∈ Icc 0 β ∧ (fun _ => (0 : ℝ)) t ∈ Icc (0 : ℝ) 0 :=
    fun t ht => ⟨⟨hβmin.le.trans (hctrl t ht).1, (hctrl t ht).2⟩, ⟨le_rfl, le_rfl⟩⟩
  have hbc : ∀ t, 0 ≤ t → γ ≤ γ / βmin * b t := fun t ht => by
    calc γ = γ / βmin * βmin := (div_mul_cancel₀ γ hβmin.ne').symm
      _ ≤ γ / βmin * b t := mul_le_mul_of_nonneg_left (hctrl t ht).1 hc.le
  have hi0 : 0 < i 0 := lt_of_le_of_lt (noEffortBoundary_mem_Icc hβmin hγ hiM.le _).1 hlt
  by_cases hs0 : s 0 ≤ γ / βmin
  · simp only [noEffortBoundary, hs0, ↓reduceIte] at hlt
    exact ⟨0, le_rfl, hlt⟩
  · have hs0' : γ / βmin < s 0 := not_le.1 hs0
    simp only [noEffortBoundary, hs0, ↓reduceIte] at hlt
    have hK : firstIntegral (γ / βmin) 0 (γ / βmin) iM <
        firstIntegral (γ / βmin) 0 (s 0) (i 0) := by
      rw [← not_le, ← le_peakOrbit_iff hβmin hγ (hc.trans hs0')]
      exact not_le.2 (max_lt_iff.1 hlt).2
    refine h.exists_lt_of_lt_firstIntegral hctrl' hγ hc le_rfl hbc (fun τ hτ _ => ?_) hs0' hi0 hK
    obtain ⟨-, hiτ⟩ := h.nonneg hctrl' h0.1 h0.2.1 hτ
    have := mul_nonneg hiτ (sub_nonneg.2 (hbc τ hτ))
    simp only [zero_mul, zero_add, add_zero]
    linarith

/-- **Outside `{i ≤ Γ_B}` every vaccination fails.** Let `β, γ, i_M > 0` and `v_M ≥ 0`, and let
`(s, i)` be a trajectory of the vaccination model (`b ≡ β`) with `v(t) ∈ [0, v_M]` for
`t ≥ 0`. If `i(0) > Γ_B(s(0))`, then `i(t) > i_M` for some `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2). -/
theorem exists_lt_of_vaccinationBoundary_lt (h : IsTrajectory γ (fun _ => β) v s i)
    (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hvM : 0 ≤ vM) (hctrl : IsVaccinationControl vM v)
    (hlt : vaccinationBoundary β γ iM vM (s 0) < i 0) :
    ∃ t, 0 ≤ t ∧ iM < i t := by
  have hc : 0 < γ / β := div_pos hγ hβ
  have hctrl' : ∀ t : ℝ, 0 ≤ t → (fun _ => β) t ∈ Icc 0 β ∧ v t ∈ Icc 0 vM :=
    fun t ht => ⟨⟨hβ.le, le_rfl⟩, hctrl t ht⟩
  have hi0 : 0 < i 0 := lt_of_le_of_lt (vaccinationBoundary_mem_Icc hβ hγ hiM _).1 hlt
  by_cases hs0 : s 0 ≤ γ / β
  · simp only [vaccinationBoundary, hs0, ↓reduceIte] at hlt
    exact ⟨0, le_rfl, hlt⟩
  · have hs0' : γ / β < s 0 := not_le.1 hs0
    have hF := (vaccinationBoundary_lt_iff hβ hγ hiM hvM hs0' hi0).1 hlt
    rw [vaccinationLevel_eq_firstIntegral hβ hγ hiM (hc.trans hs0') hi0] at hF
    refine h.exists_lt_of_lt_firstIntegral hctrl' hγ hc (div_nonneg hvM hβ.le)
      (fun _ _ => (div_mul_cancel₀ γ hβ.ne').ge) (fun τ hτ hcτ => ?_) hs0' hi0 (by linarith)
    change 0 ≤ v τ * (γ / β - s τ) + i τ * (γ / β * β - γ) + vM / β * (β * s τ - γ)
    have e : v τ * (γ / β - s τ) + i τ * (γ / β * β - γ) + vM / β * (β * s τ - γ) =
        (vM - v τ) * (s τ - γ / β) := by
      field_simp
      ring
    rw [e]
    exact mul_nonneg (sub_nonneg.2 (hctrl τ hτ).2) (sub_nonneg.2 hcτ)

/-- **The strongest lockdown keeps `{i ≤ Φ_B}` safe.** Let `β_*, γ, i_M > 0`, and let `(s, i)`
be a trajectory of the lockdown model with constant rate `b ≡ β_*` (`v ≡ 0`) and
`(s(0), i(0)) ∈ 𝕋`. If `i(0) ≤ Φ_B(s(0))`, then `i(t) ≤ i_M` for every `t ≥ 0`.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem infected_le_of_le_lockdownBoundary (h : IsTrajectory γ (fun _ => βmin) (fun _ => 0) s i)
    (hβmin : 0 < βmin) (hγ : 0 < γ) (hiM : 0 < iM) (h0 : (s 0, i 0) ∈ triangle)
    (hle : i 0 ≤ lockdownBoundary βmin γ iM (s 0)) {t : ℝ} (ht : 0 ≤ t) : i t ≤ iM := by
  rw [lockdownBoundary_eq_noEffortBoundary hβmin hγ hiM] at hle
  exact h.infected_le_of_le_noEffortBoundary (V := 0) hβmin hγ hiM
    (fun _ _ => ⟨⟨hβmin.le, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩) h0 hle ht

/-- **Maximal vaccination keeps `{i ≤ Γ_B}` safe.** Let `β, γ, i_M > 0` and `v_M ≥ 0`, and let
`(s, i)` be a trajectory of the vaccination model with constant rate `v ≡ v_M` (`b ≡ β`) and
`(s(0), i(0)) ∈ 𝕋`. If `i(0) ≤ Γ_B(s(0))`, then `i(t) ≤ i_M` for every `t ≥ 0`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2). -/
theorem infected_le_of_le_vaccinationBoundary
    (h : IsTrajectory γ (fun _ => β) (fun _ => vM) s i) (hβ : 0 < β) (hγ : 0 < γ)
    (hiM : 0 < iM) (hvM : 0 ≤ vM) (h0 : (s 0, i 0) ∈ triangle)
    (hle : i 0 ≤ vaccinationBoundary β γ iM vM (s 0)) {t : ℝ} (ht : 0 ≤ t) : i t ≤ iM := by
  have hc : 0 < γ / β := div_pos hγ hβ
  have hctrl : ∀ t : ℝ, 0 ≤ t → (fun _ => β) t ∈ Icc 0 β ∧ (fun _ => vM) t ∈ Icc 0 vM :=
    fun _ _ => ⟨⟨hβ.le, le_rfl⟩, ⟨hvM, le_rfl⟩⟩
  have hbc : ∀ τ : ℝ, 0 ≤ τ → γ / β * (fun _ => β) τ ≤ γ := fun _ _ =>
    (div_mul_cancel₀ γ hβ.ne').le
  rcases h0.2.1.eq_or_lt with hi0 | hi0
  · rw [(h.signs hctrl ht).2.2.1 hi0.symm]
    exact hiM.le
  · by_cases hs0 : s 0 ≤ γ / β
    · have h1 := h.infected_le_of_le hctrl h0.1 h0.2.1 hbc le_rfl ht hs0
      simp only [vaccinationBoundary, hs0, ↓reduceIte] at hle
      linarith
    · have hs0' : γ / β < s 0 := not_le.1 hs0
      have hF := (le_vaccinationBoundary_iff hβ hγ hiM hvM hs0' hi0).1 hle
      rw [vaccinationLevel_eq_firstIntegral hβ hγ hiM (hc.trans hs0') hi0] at hF
      refine h.infected_le_of_firstIntegral_le hctrl hc (div_nonneg hvM hβ.le) hiM hbc
        (fun τ _ _ => ?_) hs0' hi0 (by linarith) ht
      change vM * (γ / β - s τ) + i τ * (γ / β * β - γ) + vM / β * (β * s τ - γ) ≤ 0
      have e : vM * (γ / β - s τ) + i τ * (γ / β * β - γ) + vM / β * (β * s τ - γ) = 0 := by
        field_simp
        ring
      rw [e]

end IsTrajectory

/-- **Maximal forward invariant set under vaccination.** Let `β, γ, i_M > 0` and
`v_M ≥ 0`. For the vaccination model `s' = -β s i - v(t) s`, `i' = β s i - γ i` with
`v(t) ∈ [0, v_M]`, among trajectories with right derivatives, the states of `𝕋` from which every
control keeps `i(t) ≤ i_M` for all `t ≥ 0` are exactly `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1). -/
theorem invariantSet_vaccination (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hvM : 0 ≤ vM) :
    invariantSet (IsVaccinationControl vM) (IsTrajectory γ fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} := by
  ext ⟨s₀, i₀⟩
  constructor
  · rintro ⟨hT, hall⟩
    refine ⟨hT, not_lt.1 fun hlt => ?_⟩
    obtain ⟨s, i, hsi, hs, hi⟩ := exists_isTrajectory_const hγ.le hβ.le le_rfl hT.1 hT.2.1
    obtain ⟨t, ht, hgt⟩ := hsi.exists_lt_of_noEffortBoundary_lt hβ hγ hiM
      (by rw [hs, hi]; exact hlt)
    exact absurd (hall (fun _ => 0) (fun _ _ => ⟨le_rfl, hvM⟩) s i hsi hs hi t ht)
      (not_le.2 hgt)
  · rintro ⟨hT, hle⟩
    exact ⟨hT, fun v hv s i hsi hs hi t ht => hsi.infected_le_of_le_noEffortBoundary hβ hγ hiM
      (fun τ hτ => ⟨⟨hβ.le, le_rfl⟩, hv τ hτ⟩) (by rw [hs, hi]; exact hT)
      (by rw [hs, hi]; exact hle) ht⟩

/-- **No-effort set of the SIR model under an ICU constraint.** Let `β, γ, i_M > 0`. Among
trajectories with right derivatives, the states of `𝕋` from which the uncontrolled SIR model
(`b ≡ β`, `v ≡ 0`) keeps `i(t) ≤ i_M` for all `t ≥ 0` are exactly `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1). -/
theorem noEffortSet_eq (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    noEffortSet (IsTrajectory γ fun _ => β) (fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} := by
  ext ⟨s₀, i₀⟩
  constructor
  · rintro ⟨hT, hall⟩
    refine ⟨hT, not_lt.1 fun hlt => ?_⟩
    obtain ⟨s, i, hsi, hs, hi⟩ := exists_isTrajectory_const hγ.le hβ.le le_rfl hT.1 hT.2.1
    obtain ⟨t, ht, hgt⟩ := hsi.exists_lt_of_noEffortBoundary_lt hβ hγ hiM
      (by rw [hs, hi]; exact hlt)
    exact absurd (hall s i hsi hs hi t ht) (not_le.2 hgt)
  · rintro ⟨hT, hle⟩
    exact ⟨hT, fun s i hsi hs hi t ht => hsi.infected_le_of_le_noEffortBoundary (V := 0) hβ hγ
      hiM (fun _ _ => ⟨⟨hβ.le, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩) (by rw [hs, hi]; exact hT)
      (by rw [hs, hi]; exact hle) ht⟩

/-- **No-effort set under lockdown.** Let `β, γ, i_M > 0`. For the lockdown model with
the uncontrolled rate `b ≡ β`, the no-effort set is `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`: it is the
no-effort set of the vaccination model (`noEffortSet_eq`).

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (1). -/
theorem noEffortSet_lockdown_eq (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) :
    noEffortSet (fun b => IsTrajectory γ b fun _ => 0) (fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} :=
  noEffortSet_eq hβ hγ hiM

/-- **Maximal forward invariant set under lockdown.** Let `0 < β_* ≤ β` and `γ, i_M > 0`.
For the lockdown model `s' = -b(t) s i`, `i' = b(t) s i - γ i` with `b(t) ∈ [β_*, β]`, among
trajectories with right derivatives, the states of `𝕋` from which every control keeps
`i(t) ≤ i_M` for all `t ≥ 0` are exactly `{(s, i) ∈ 𝕋 | i ≤ Γ_A(s)}`.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem invariantSet_lockdown (hβmin : 0 < βmin) (hle : βmin ≤ β) (hγ : 0 < γ) (hiM : 0 < iM) :
    invariantSet (IsLockdownControl βmin β) (fun b => IsTrajectory γ b fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ noEffortBoundary β γ iM x.1} := by
  have hβ : 0 < β := hβmin.trans_le hle
  ext ⟨s₀, i₀⟩
  constructor
  · rintro ⟨hT, hall⟩
    refine ⟨hT, not_lt.1 fun hlt => ?_⟩
    obtain ⟨s, i, hsi, hs, hi⟩ := exists_isTrajectory_const hγ.le hβ.le le_rfl hT.1 hT.2.1
    obtain ⟨t, ht, hgt⟩ := hsi.exists_lt_of_noEffortBoundary_lt hβ hγ hiM
      (by rw [hs, hi]; exact hlt)
    exact absurd (hall (fun _ => β) (fun _ _ => ⟨hle, le_rfl⟩) s i hsi hs hi t ht)
      (not_le.2 hgt)
  · rintro ⟨hT, hle'⟩
    exact ⟨hT, fun b hb s i hsi hs hi t ht => hsi.infected_le_of_le_noEffortBoundary (V := 0) hβ
      hγ hiM (fun τ hτ => ⟨⟨hβmin.le.trans (hb τ hτ).1, (hb τ hτ).2⟩, ⟨le_rfl, le_rfl⟩⟩)
      (by rw [hs, hi]; exact hT) (by rw [hs, hi]; exact hle') ht⟩

/-- **Viable set under lockdown.** Let `0 < β_* ≤ β` and `γ, i_M > 0`. For the lockdown
model with `b(t) ∈ [β_*, β]`, among trajectories with right derivatives, the states of `𝕋` from
which some control keeps `i(t) ≤ i_M` for all `t ≥ 0` are exactly `{(s, i) ∈ 𝕋 | i ≤ Φ_B(s)}`;
the constant control `b ≡ β_*` does so from each of them.

Source: Avram, Freddi and Goreac, arXiv:2108.10589, Section 2. -/
theorem viableSet_lockdown (hβmin : 0 < βmin) (hle : βmin ≤ β) (hγ : 0 < γ) (hiM : 0 < iM) :
    viableSet (IsLockdownControl βmin β) (fun b => IsTrajectory γ b fun _ => 0) iM =
      {x | x ∈ triangle ∧ x.2 ≤ lockdownBoundary βmin γ iM x.1} := by
  ext ⟨s₀, i₀⟩
  constructor
  · rintro ⟨hT, b, hb, s, i, hsi, hs, hi, hall⟩
    refine ⟨hT, not_lt.1 fun hlt => ?_⟩
    obtain ⟨t, ht, hgt⟩ := hsi.exists_lt_of_lockdownBoundary_lt hβmin hγ hiM hb
      (by rw [hs, hi]; exact hT) (by rw [hs, hi]; exact hlt)
    exact absurd (hall t ht) (not_le.2 hgt)
  · rintro ⟨hT, hle'⟩
    obtain ⟨s, i, hsi, hs, hi⟩ := exists_isTrajectory_const hγ.le hβmin.le le_rfl hT.1 hT.2.1
    exact ⟨hT, fun _ => βmin, fun _ _ => ⟨le_rfl, hle⟩, s, i, hsi, hs, hi, fun t ht =>
      hsi.infected_le_of_le_lockdownBoundary hβmin hγ hiM (by rw [hs, hi]; exact hT)
        (by rw [hs, hi]; exact hle') ht⟩

/-- **Viable set under vaccination.** Let `β, γ, i_M > 0` and `v_M ≥ 0`. For the
vaccination model with `v(t) ∈ [0, v_M]`, among trajectories with right derivatives, the states
of `𝕋` from which some control keeps `i(t) ≤ i_M` for all `t ≥ 0` are exactly
`{(s, i) ∈ 𝕋 | i ≤ Γ_B(s)}`; the constant control `v ≡ v_M` does so from each of them.

Source: Della Rossa, Freddi and Goreac, arXiv:2407.08425, Theorem 3.5 (2). -/
theorem viableSet_vaccination (hβ : 0 < β) (hγ : 0 < γ) (hiM : 0 < iM) (hvM : 0 ≤ vM) :
    viableSet (IsVaccinationControl vM) (IsTrajectory γ fun _ => β) iM =
      {x | x ∈ triangle ∧ x.2 ≤ vaccinationBoundary β γ iM vM x.1} := by
  ext ⟨s₀, i₀⟩
  constructor
  · rintro ⟨hT, v, hv, s, i, hsi, hs, hi, hall⟩
    refine ⟨hT, not_lt.1 fun hlt => ?_⟩
    obtain ⟨t, ht, hgt⟩ := hsi.exists_lt_of_vaccinationBoundary_lt hβ hγ hiM hvM hv
      (by rw [hs, hi]; exact hlt)
    exact absurd (hall t ht) (not_le.2 hgt)
  · rintro ⟨hT, hle⟩
    obtain ⟨s, i, hsi, hs, hi⟩ := exists_isTrajectory_const hγ.le hβ.le hvM hT.1 hT.2.1
    exact ⟨hT, fun _ => vM, fun _ _ => ⟨hvM, le_rfl⟩, s, i, hsi, hs, hi, fun t ht =>
      hsi.infected_le_of_le_vaccinationBoundary hβ hγ hiM hvM (by rw [hs, hi]; exact hT)
        (by rw [hs, hi]; exact hle) ht⟩

end Viability

end Domains.Biology.Epidemiology.SIRICUViability
