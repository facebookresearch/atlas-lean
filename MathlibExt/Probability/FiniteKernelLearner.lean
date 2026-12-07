/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/ProjectionMoments.lean`, lines 120–310 (OpenAI, `openai/math`):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
The source file has no separate copyright notice. The project is licensed under Apache-2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: Anonymous (source file history).
Adapted portions: stop actions, terminal tagging and output laws, angular-success lower
integrals, and the completed-rule and joint measurability conditions.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import MathlibExt.Probability.SubsphereRegressionModel
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite kernel learners with terminal tags

A rule produces a stop bit and a next state, first without data and then after each exact
Gaussian regression observation. A stop retains both its time and state; otherwise the state
at the horizon is tagged. The output law at that tag is mixed into a joint law of tags and
unit vectors. Lower integrals define success even in the absence of joint measurability.
An outer lower integral over an arbitrary seed measure need not be normalized; interpreting it
as a success probability also requires a probability seed measure.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MathlibExt.Probability
namespace FiniteKernelLearner

/-- The space of a single Gaussian row. -/
abbrev Row (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The raw rows of an experiment of horizon `T`. -/
abbrev Rows (d T : ℕ) := Fin T → Row d

/-- A row and its real-valued label. -/
abbrev Observation (d : ℕ) := Row d × ℝ

/-- The space of signals and outputs, consisting of unit vectors. -/
noncomputable abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : Row d) 1

/-- A state of a learner with `M` bits of memory. -/
abbrev State (M : ℕ) := Fin (2 ^ M)

/-- A stop bit (`true` means stop) and a destination state. -/
abbrev Action (M : ℕ) := Bool × State M

/-- A terminal time (including zero and the horizon) and the terminal state. -/
abbrev Tag (M T : ℕ) := Fin (T + 1) × State M

/-- An active state or an absorbing terminal tag. -/
abbrev RunState (M T : ℕ) := State M ⊕ Tag M T

/-- A tagged unit output. -/
abbrev Result (d M T : ℕ) := Tag M T × UnitSphere d

end FiniteKernelLearner

/-- A finite stochastic rule for a single fixed seed. Its transition at index `i` reads row
`i` at time `i + 1`. The data do not require measurability in the observation. -/
structure FiniteKernelLearner (d M T : ℕ) where
  /-- The distribution of actions at time zero, before any observation. -/
  initial : PMF (FiniteKernelLearner.Action M)
  /-- The distribution of actions given the row index, active state and labelled row. -/
  transition : Fin T → FiniteKernelLearner.State M → FiniteKernelLearner.Observation d →
    PMF (FiniteKernelLearner.Action M)
  /-- The unit-output measure at each possible terminal time and state. -/
  output : FiniteKernelLearner.Tag M T → Measure (FiniteKernelLearner.UnitSphere d)
  /-- Every terminal output measure has mass one. -/
  output_probability : ∀ p, IsProbabilityMeasure (output p)

namespace FiniteKernelLearner

variable {d M T : ℕ}

local instance : MeasurableSingletonClass (RunState M T) := by
  refine ⟨?_⟩
  intro q
  cases q with
  | inl q =>
    have h : MeasurableSet (Sum.inl '' ({q} : Set (State M)) : Set (RunState M T)) :=
      measurableSet_inl_image.mpr (measurableSet_singleton q)
    simpa only [Set.image_singleton] using h
  | inr p =>
    have h : MeasurableSet (Sum.inr '' ({p} : Set (Tag M T)) : Set (RunState M T)) :=
      measurableSet_inr_image.mpr (measurableSet_singleton p)
    simpa only [Set.image_singleton] using h

/-- Pair each row with its exact regression label against the fixed unit signal. -/
noncomputable def labelledRows (s : UnitSphere d) (x : Rows d T) (i : Fin T) : Observation d :=
  (x i, ⟪s.val, x i⟫)

/-- Row order and the exact labels are preserved in the observation array. -/
@[simp] theorem labelledRows_apply (s : UnitSphere d) (x : Rows d T) (i : Fin T) :
    labelledRows s x i = (x i, ⟪s.val, x i⟫) := by rfl

/-- Interpret an action at its current time, forming a tag only when it stops. -/
def destination (t : Fin (T + 1)) (a : Action M) : RunState M T :=
  if a.1 then .inr (t, a.2) else .inl a.2

/-- A continue action leaves its destination state active. -/
@[simp] theorem destination_continue (t : Fin (T + 1)) (q : State M) :
    destination t (false, q) = .inl q := by rfl

/-- A stop action tags its destination state with the current time. -/
@[simp] theorem destination_stop (t : Fin (T + 1)) (q : State M) :
    destination t (true, q) = .inr (t, q) := by rfl

/-- The one-step action law on run states. A stopped branch does not call the transition rule. -/
noncomputable def step (K : FiniteKernelLearner d M T) (i : Fin T) (obs : Observation d) :
    RunState M T → PMF (RunState M T)
  | .inl q => (K.transition i q obs).bind (fun a ↦ PMF.pure (destination i.succ a))
  | .inr p => PMF.pure (.inr p)

/-- An active branch follows the transition rule and interprets its action at time `i + 1`. -/
theorem step_active (K : FiniteKernelLearner d M T) (i : Fin T) (obs : Observation d)
    (q : State M) :
    K.step i obs (.inl q) =
      (K.transition i q obs).bind (fun a ↦ PMF.pure (destination i.succ a)) := by rfl

/-- The full terminal tag is absorbing. -/
@[simp] theorem step_stopped (K : FiniteKernelLearner d M T) (i : Fin T) (obs : Observation d)
    (p : Tag M T) : K.step i obs (.inr p) = PMF.pure (.inr p) := by rfl

/-- The run-state PMF after a given number of rows, saturated at the horizon. The execution
uses the initial action at time zero and then the observations in increasing row order. -/
noncomputable def run (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d) :
    ℕ → PMF (RunState M T)
  | 0 => K.initial.bind (fun a ↦ PMF.pure (destination 0 a))
  | i + 1 => if hi : i < T then
      (run K obs i).bind (K.step ⟨i, hi⟩ (obs ⟨i, hi⟩))
    else run K obs i

/-- The initial action is interpreted at time zero, before reading any row. -/
theorem run_zero (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d) :
    K.run obs 0 = K.initial.bind (fun a ↦ PMF.pure (destination 0 a)) := by rfl

/-- The next step consumes exactly observation `i` when there is an available row. -/
theorem run_succ (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d)
    (i : ℕ) (hi : i < T) :
    K.run obs (i + 1) = (K.run obs i).bind (K.step ⟨i, hi⟩ (obs ⟨i, hi⟩)) := by
  rw [run, dite_eq_left hi]

/-- No additional transition is taken past the horizon. -/
theorem run_succ_of_le (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d)
    {i : ℕ} (hi : T ≤ i) : K.run obs (i + 1) = K.run obs i := by
  rw [run, dite_eq_right (Nat.not_lt.mpr hi)]

/-- Read the terminal tag at the horizon, using time `T` for a still-active branch. -/
def terminalTag : RunState M T → Tag M T
  | .inl q => (Fin.last T, q)
  | .inr p => p

/-- An active state at the horizon is tagged with time `T`. -/
@[simp] theorem terminalTag_active (q : State M) :
    terminalTag (.inl q : RunState M T) = (Fin.last T, q) := by rfl

/-- A stopped state retains its recorded time and state. -/
@[simp] theorem terminalTag_stopped (p : Tag M T) : terminalTag (.inr p) = p := by rfl

private noncomputable def taggedOutput (K : FiniteKernelLearner d M T) (q : RunState M T) :
    Measure (Result d M T) :=
  (K.output (terminalTag q)).map (fun y ↦ (terminalTag q, y))

private theorem taggedOutput_apply (K : FiniteKernelLearner d M T) (q : RunState M T)
    {B : Set (Result d M T)} (hB : MeasurableSet B) :
    K.taggedOutput q B = K.output (terminalTag q) ((fun y ↦ (terminalTag q, y)) ⁻¹' B) := by
  have h : Measurable (fun y : UnitSphere d ↦ (terminalTag q, y)) := by fun_prop
  exact Measure.map_apply h hB

/-- For a fixed observation array, mix the terminal output measures against the horizon PMF,
retaining the terminal time and state in the result. -/
noncomputable def jointLaw (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d) :
    Measure (Result d M T) :=
  (K.run obs T).toMeasure.bind K.taggedOutput

/-- A measurable event's joint mass is the finite average over terminal branches. -/
theorem jointLaw_apply (K : FiniteKernelLearner d M T) (obs : Fin T → Observation d)
    {B : Set (Result d M T)} (hB : MeasurableSet B) :
    K.jointLaw obs B = ∑ q, K.run obs T q *
      K.output (terminalTag q) ((fun y ↦ (terminalTag q, y)) ⁻¹' B) := by
  rw [jointLaw, Measure.bind_apply hB (measurable_of_countable K.taggedOutput).aemeasurable,
    lintegral_fintype]
  simp only [taggedOutput_apply K _ hB,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

/-- If the horizon PMF is a point mass, only the corresponding terminal branch contributes. -/
theorem jointLaw_apply_of_run_eq_pure (K : FiniteKernelLearner d M T)
    (obs : Fin T → Observation d) {q : RunState M T} (hq : K.run obs T = PMF.pure q)
    {B : Set (Result d M T)} (hB : MeasurableSet B) :
    K.jointLaw obs B = K.output (terminalTag q) ((fun y ↦ (terminalTag q, y)) ⁻¹' B) := by
  classical
  rw [K.jointLaw_apply obs hB, hq, Finset.sum_eq_single q]
  · simp [PMF.pure_apply]
  · intro p _ hp
    have hz : PMF.pure q p = 0 := by
      simp [PMF.pure_apply, hp]
    rw [hz, zero_mul]
  · simp

/-- For any fixed observation array the joint terminal law is a probability measure. -/
instance isProbabilityMeasure_jointLaw (K : FiniteKernelLearner d M T)
    (obs : Fin T → Observation d) : IsProbabilityMeasure (K.jointLaw obs) where
  measure_univ := by
    have h (q : RunState M T) : K.taggedOutput q Set.univ = 1 := by
      rw [taggedOutput_apply K q MeasurableSet.univ, Set.preimage_univ]
      exact (K.output_probability (terminalTag q)).measure_univ
    rw [jointLaw, Measure.bind_apply MeasurableSet.univ
      (measurable_of_countable K.taggedOutput).aemeasurable]
    simp [h]

/-- Uniform spherical volume, normalized when `d > 0`. At `d = 0` it is the zero measure,
not a probability measure on the empty unit sphere. -/
noncomputable def sphereLaw (d : ℕ) : Measure (UnitSphere d) :=
  let σ := (volume : Measure (Row d)).toSphere
  (σ Set.univ)⁻¹ • σ

/-- The spherical law has total mass one in positive dimension. -/
theorem isProbabilityMeasure_sphereLaw (hd : 0 < d) : IsProbabilityMeasure (sphereLaw d) := by
  refine ⟨?_⟩
  rw [sphereLaw, smul_apply]
  apply ENNReal.inv_mul_cancel
  · rw [Measure.measure_univ_ne_zero]
    intro h
    apply hd.ne'
    simpa using (Measure.toSphere_eq_zero_iff_finrank (volume : Measure (Row d))).mp h
  · exact measure_ne_top _ _

/-- The normalization yields zero in dimension zero. -/
@[simp] theorem sphereLaw_zero : sphereLaw 0 = 0 := by
  have h := (Measure.toSphere_eq_zero_iff_finrank (volume : Measure (Row 0))).mpr (by simp)
  simp [sphereLaw, h]

/-- In dimension zero no rule can supply the required unit-output probability measures. -/
theorem isEmpty_zeroDim : IsEmpty (FiniteKernelLearner 0 M T) := by
  refine ⟨fun K ↦ ?_⟩
  have hU : (Set.univ : Set (UnitSphere 0)) = ∅ := by
    apply Set.ext
    intro u
    have hv : u.val = 0 := by
      ext i
      exact Fin.elim0 i
    have hn : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    simp [hv] at hn
  let p : Tag M T := (0, ⟨0, pow_pos (by decide : 0 < (2 : ℕ)) _⟩)
  have h := (K.output_probability p).measure_univ
  rw [hU, measure_empty] at h
  exact zero_ne_one h

/-- The angular error between unit vectors is the arccosine of their real inner product. -/
noncomputable def angularError (s y : UnitSphere d) : ℝ :=
  Real.arccos ⟪s.val, y.val⟫

/-- The angular error formula for two unit vectors. -/
theorem angularError_eq (s y : UnitSphere d) :
    angularError s y = Real.arccos ⟪s.val, y.val⟫ := by rfl

/-- Tagged outputs whose tags are allowed and whose angular error is at most `ε`. -/
def successEvent (ε : ℝ) (s : UnitSphere d) (tags : Set (Tag M T)) : Set (Result d M T) :=
  {r | r.1 ∈ tags ∧ angularError s r.2 ≤ ε}

/-- Membership in the tagged angular-success event. -/
@[simp] theorem mem_successEvent (ε : ℝ) (s : UnitSphere d) (tags : Set (Tag M T))
    (r : Result d M T) : r ∈ successEvent ε s tags ↔ r.1 ∈ tags ∧ angularError s r.2 ≤ ε :=
  Iff.rfl

/-- At fixed signal and tolerance, the tagged success event is measurable. -/
theorem measurableSet_successEvent (ε : ℝ) (s : UnitSphere d) (tags : Set (Tag M T)) :
    MeasurableSet (successEvent ε s tags) := by
  have hInner : Continuous (fun y : UnitSphere d ↦ ⟪s.val, y.val⟫) :=
    continuous_const.inner continuous_subtype_val
  have hError : Continuous (fun y : UnitSphere d ↦ angularError s y) :=
    Real.continuous_arccos.comp hInner
  exact ((Set.to_countable tags).measurableSet.preimage measurable_fst).inter
    (measurableSet_le (hError.measurable.comp measurable_snd) measurable_const)

/-- Conditional angular-success mass at fixed seed, signal and rows. The default includes all
terminal tags; a singleton selects a specific terminal time and state. -/
noncomputable def conditionalSuccess (K : FiniteKernelLearner d M T) (ε : ℝ) (s : UnitSphere d)
    (x : Rows d T) (tags : Set (Tag M T) := Set.univ) : ℝ≥0∞ :=
  K.jointLaw (labelledRows s x) (successEvent ε s tags)

/-- The conditional mass is evaluated in the joint law for the exactly labelled rows. -/
theorem conditionalSuccess_eq (K : FiniteKernelLearner d M T) (ε : ℝ) (s : UnitSphere d)
    (x : Rows d T) (tags : Set (Tag M T)) :
    K.conditionalSuccess ε s x tags = K.jointLaw (labelledRows s x) (successEvent ε s tags) := by
  rfl

/-- The fixed-seed lower mean over the uniform sphere and independent standard Gaussian rows.
The default does not restrict the terminal tag. -/
@[expose] noncomputable def uniformSuccess (K : FiniteKernelLearner d M T) (ε : ℝ)
    (tags : Set (Tag M T) := Set.univ) : ℝ≥0∞ :=
  ∫⁻ z : UnitSphere d × Rows d T, K.conditionalSuccess ε z.1 z.2 tags
    ∂((sphereLaw d).prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))

/-- Fixed-seed lower mean restricted to a given terminal time, with any terminal state. -/
@[expose] noncomputable def uniformFixedSuccess (K : FiniteKernelLearner d M T) (ε : ℝ)
    (t : Fin (T + 1)) : ℝ≥0∞ :=
  K.uniformSuccess ε {p | p.1 = t}

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The outer lower integral of the fixed-seed success values, without exchanging integrals or
imposing joint measurability. This is unnormalized for an arbitrary seed measure `ρ`; a
probability interpretation requires `ρ` to be a probability measure. -/
@[expose] noncomputable def seededSuccess (K : Ξ → FiniteKernelLearner d M T) (ρ : Measure Ξ)
    (ε : ℝ) (tags : Set (Tag M T) := Set.univ) : ℝ≥0∞ :=
  ∫⁻ ξ, (K ξ).uniformSuccess ε tags ∂ρ

/-- The outer lower integral at a given terminal time, unnormalized for an arbitrary seed
measure `ρ`. A probability interpretation requires `ρ` to be a probability measure. -/
@[expose] noncomputable def seededFixedSuccess (K : Ξ → FiniteKernelLearner d M T)
    (ρ : Measure Ξ) (ε : ℝ) (t : Fin (T + 1)) : ℝ≥0∞ :=
  seededSuccess K ρ ε {p | p.1 = t}

/-- The lower integral for a fixed signal against the seed–rows product measure. It is
unnormalized for arbitrary `ρ`; a probability interpretation requires a probability seed
measure. -/
@[expose] noncomputable def seededPointwiseSuccess (K : Ξ → FiniteKernelLearner d M T)
    (ρ : Measure Ξ) (ε : ℝ) (s : UnitSphere d) : ℝ≥0∞ :=
  ∫⁻ z : Ξ × Rows d T, (K z.1).conditionalSuccess ε s z.2
    ∂(ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))

/-- The joint a.e. measurability condition for the pointwise branch, separate from any
measurability condition at a fixed seed. -/
@[expose] def JointSuccessMeasurable (K : Ξ → FiniteKernelLearner d M T) (ρ : Measure Ξ)
    (ε : ℝ) : Prop :=
  AEMeasurable (fun z : UnitSphere d × (Ξ × Rows d T) ↦
    (K z.2.1).conditionalSuccess ε z.1 z.2.2)
    ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))

/-- The product of standard Gaussian row measure and Lebesgue label measure. This is not the
law of an exactly labelled row. -/
noncomputable def observationReference (d : ℕ) : Measure (Observation d) :=
  (stdGaussian (Row d)).prod (volume : Measure ℝ)

/-- Rule-by-rule a.e. measurability of the transition atoms against the independent reference
measure. This condition does not assert joint a.e. measurability across seeds. -/
@[expose] def CompletedRules (K : FiniteKernelLearner d M T) : Prop :=
  ∀ i q a, AEMeasurable (fun obs ↦ K.transition i q obs a) (observationReference d)

end FiniteKernelLearner
end MathlibExt.Probability
