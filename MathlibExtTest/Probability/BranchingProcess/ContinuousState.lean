/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.ContinuousState

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.ContinuousStateBranching

open MathlibExt.Probability.ContinuousStateBranching

example : expNeg 0 = 1 ∧ expNeg ∞ = 0 := by simp

/-- The quadratic mechanism `ψ(q) = q + q²`, with no jump part. -/
noncomputable def quadratic : Mechanism where
  drift := 1
  diffusion := 1
  jumps := 0
  drift_pos := by norm_num
  jumps_regular := inferInstance
  levy_integrable := by simp
  nontrivial := Or.inl (by norm_num)

example (q : ℝ) : quadratic.psi q = q + q ^ 2 := by simp [quadratic, Mechanism.psi]

example : quadratic.secondMoment = 2 := by simp [quadratic, Mechanism.secondMoment]

example (U : LaplaceFlow quadratic) : 0 < U.u 1 0 := by simp

/-- A path which is zero before birth and then grows continuously to mass one. -/
noncomputable def ramp (s : ℝ) : ℝ≥0 := min 1 s.toNNReal

/-- Toy mass paths. The `false` mark is positive precisely between ages zero and three.
This tests the clan observables, not the CB or Poisson law. -/
noncomputable def toyPaths : MassPaths Bool where
  mass s y := if y then ramp s else min (ramp s) (ramp (3 - s))
  measurable_mass := by
    change Measurable (fun (p : ℝ × Bool) =>
      if p.2 then ramp p.1 else min (ramp p.1) (ramp (3 - p.1)))
    have hr : Continuous ramp := continuous_const.min continuous_real_toNNReal
    exact hr.measurable.comp measurable_fst |>.ite
      (measurableSet_eq_fun measurable_snd measurable_const)
      ((hr.measurable.comp measurable_fst).min
        (hr.measurable.comp (measurable_const.sub measurable_fst)))
  zero_before_birth y s hs := by
    cases y with
    | false => simp [ramp, Real.toNNReal_of_nonpos hs.le]
    | true => simp [ramp, Real.toNNReal_of_nonpos hs.le]
  cadlag y := by
    have hr : Continuous ramp := continuous_const.min continuous_real_toNNReal
    cases y
    · simpa using (hr.min (hr.comp (continuous_const.sub continuous_id))).isCadlag
    · simpa using hr.isCadlag

/-- Clan 0 is extinct at time zero, clan 1 is oldest alive, clan 2 is younger, and the rest
are born in the future. -/
noncomputable def toyBirth (i : ℕ) (_ : Unit) : ℝ :=
  if i = 0 then -4 else if i = 1 then -2 else if i = 2 then -1 else 1

/-- Only clan 1 has the always-positive post-birth path. -/
def toyMark (i : ℕ) (_ : Unit) : Bool := i == 1

example : oldestAge toyPaths toyBirth toyMark () = 2 := by
  unfold oldestAge
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rcases i with _ | _ | _ | i <;> simp [toyPaths, toyBirth, toyMark, ramp] <;> norm_num
  · simpa [toyPaths, toyBirth, toyMark, ramp] using
      (le_iSup (fun i : ℕ => if 0 < toyPaths.mass (-toyBirth i ()) (toyMark i ())
        then ENNReal.ofReal (-toyBirth i ()) else 0) 1)

example : olderMass toyPaths toyBirth toyMark 2 () = 1 := by
  unfold olderMass
  rw [tsum_eq_single 0]
  · norm_num [toyPaths, toyBirth, toyMark, ramp]
  · intro i hi
    rcases i with _ | _ | _ | i
    all_goals try contradiction
    all_goals norm_num [toyPaths, toyBirth, toyMark, ramp, hi]

example : sameAgeMass toyPaths toyBirth toyMark 2 () = 1 := by
  unfold sameAgeMass
  rw [tsum_eq_single 1]
  · norm_num [toyPaths, toyBirth, toyMark, ramp]
  · intro i hi
    rcases i with _ | _ | _ | i
    all_goals try contradiction
    all_goals norm_num [toyPaths, toyBirth, toyMark, ramp, hi]

example : youngerMass toyPaths toyBirth toyMark 2 () = 1 := by
  unfold youngerMass
  rw [tsum_eq_single 2]
  · norm_num [toyPaths, toyBirth, toyMark, ramp]
  · intro i hi
    rcases i with _ | _ | _ | i
    all_goals try contradiction
    all_goals norm_num [toyPaths, toyBirth, toyMark, ramp, hi]

example : toyMark 1 () ∈ toyPaths.nonzeroExcursions := by
  rw [toyPaths.mem_nonzeroExcursions_iff]
  exact ⟨1, by norm_num, by norm_num [toyPaths, toyMark, ramp]⟩

example (Path : Type*) [MeasurableSpace Path] (M : MassPaths Path) (y : Path)
    (hy : ∀ t : ℝ, M.mass t y = 0) : y ∉ M.nonzeroExcursions := by
  simp [M.mem_nonzeroExcursions_iff, hy]

example : Measurable (fun ω =>
    olderMass toyPaths toyBirth toyMark (oldestAge toyPaths toyBirth toyMark ω).toReal ω) := by
  have hb (i : ℕ) : Measurable (toyBirth i) := measurable_const
  have hm (i : ℕ) : Measurable (toyMark i) := measurable_const
  exact measurable_olderMass _ _ _ hb hm _ (measurable_oldestAge _ _ _ hb hm).ennreal_toReal

section VoidProbability

variable {B : Mechanism} {U : LaplaceFlow B} {Path Ω : Type*}
  [MeasurableSpace Path] [MeasurableSpace Ω] {C : PathLaws U Path} {P : Measure Ω}
  (cloud : ClanCloud C P)

/-- The graph of one deterministic birth time has zero intensity, even with infinite mark
intensity. -/
example (t : ℝ) : P {ω | ∀ i, cloud.birth i ω ≠ t} = 1 := by
  have h := cloud.void_probability ((measurableSet_singleton t).prod MeasurableSet.univ)
  simpa [Set.mem_prod, Measure.prod_prod, Real.volume_singleton] using h

/-- A region with all birth times and a positive measure of marks has infinite intensity. -/
example {S : Set Path} (hS : MeasurableSet S) (hpos : 0 < C.clanIntensity S) :
    P {ω | ∀ i, cloud.mark i ω ∉ S} = 0 := by
  have h := cloud.void_probability ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod hS)
  rw [Measure.prod_prod, Real.volume_univ, ENNReal.top_mul hpos.ne', expNeg_top] at h
  simpa [Set.mem_prod] using h

end VoidProbability

end MathlibExtTest.Probability.ContinuousStateBranching
