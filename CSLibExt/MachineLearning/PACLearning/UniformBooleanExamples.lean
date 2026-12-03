/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Uniform

/-!
# Learning from uniform random examples

For a supplied deterministic CSLib learner, test the probability of error strictly above the
threshold on an independent uniform sample labeled by the target. Prediction error is
`trueError` under the uniform cube measure. The hypothesis need not belong to the concept
class. For accuracy and confidence parameters in `(0,1)`, existence of a passing learner is
equivalent to CSLib's PAC predicate for the realizable uniform family.

## References

* Nathan Linial, Yishay Mansour, and Noam Nisan, *Constant Depth Circuits, Fourier Transform,
  and Learnability*, Journal of the ACM 40 (1993), 607–620, §4, pp. 615–616.
* Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §3.4.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

variable {n m : ℕ}

local notation "cubeLaw" => Measure.uniformOfFinset Finset.univ

/-- **Learning from uniform random examples.** For each target `f` in `C`, draw `m`
independent uniform Boolean `n`-vectors (with replacement), label each by `f`, and apply
the fixed learner `A`. Its hypothesis has `trueError` under the uniform cube measure strictly
greater than `ε` with probability at most `δ`. The cube at `n = 0` contains one input, the empty
vector; at `m = 0` the sample is the unique empty sequence. The formula includes the endpoint
values of the nonnegative parameters; `1 - δ` is the confidence when `δ ≤ 1`. See Linial,
Mansour, and Nisan (1993), §4, pp. 615–616. -/
def LearnsUniformExamples (A : Learner (Fin n → Bool) Bool m)
    (C : ConceptClass (Fin n → Bool) Bool) (ε δ : ℝ≥0) : Prop :=
  ∀ f ∈ C, Measure.pi (fun _ : Fin m => cubeLaw)
    {s : Fin m → Fin n → Bool | (ε : ℝ≥0∞) < trueError cubeLaw f (A fun j => (s j, f (s j)))} ≤
      (δ : ℝ≥0∞)

private theorem uniform_finset_univ_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Set X) :
    Measure.uniformOfFinset Finset.univ S = (S.ncard : ℝ≥0∞) / Fintype.card X := by
  classical
  rw [Measure.uniformOfFinset_apply, Finset.card_univ]
  have h : (↑(Finset.univ.filter (· ∈ S)) : Set X) = S := by ext x; simp
  have hc := congrArg Set.ncard h
  rw [Set.ncard_coe_finset] at hc
  rw [hc]

private theorem isProbabilityMeasure_uniform_univ {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset X)) := by
  constructor
  rw [uniform_finset_univ_apply, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact ENNReal.div_self (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0))
    (ENNReal.natCast_ne_top _)

/-- **Counting uniform prediction errors.** Under the uniform measure on the cube `Fin n → Bool`,
the true error of a hypothesis `h` against a target `f` is the number of inputs `x` with
`h x ≠ f x`, divided by `2 ^ n`. -/
theorem uniformError_eq_count (f h : (Fin n → Bool) → Bool) :
    trueError cubeLaw f h = ({x | h x ≠ f x}.ncard : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  simp [trueError, uniform_finset_univ_apply]

private theorem pi_uniform_univ (m n : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n → Bool)) := by
  let := isProbabilityMeasure_uniform_univ (X := Fin n → Bool)
  apply Measure.ext_of_singleton
  intro s
  simp [Measure.pi_singleton, Measure.uniformOfFinset_apply_singleton, ← ENNReal.inv_pow]

/-- **Counting failed samples.** `LearnsUniformExamples A C ε δ` holds exactly when, for every
target `f ∈ C`, the following count, divided by `(2 ^ n) ^ m`, is at most `δ`: the number of
input samples `s : Fin m → Fin n → Bool` for which the learner, given the labelled sample
`(s j, f (s j))`, returns a hypothesis whose true error under the uniform measure is strictly
above `ε`. Each of the `(2 ^ n) ^ m` ordered samples has the same mass. -/
theorem learnsUniformExamples_iff_count (A : Learner (Fin n → Bool) Bool m)
    (C : ConceptClass (Fin n → Bool) Bool) (ε δ : ℝ≥0) :
    LearnsUniformExamples A C ε δ ↔
      ∀ f ∈ C, ({s : Fin m → Fin n → Bool |
        (ε : ℝ≥0∞) < trueError cubeLaw f (A fun j => (s j, f (s j)))}.ncard : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ n) ^ m ≤ (δ : ℝ≥0∞) := by
  simp [LearnsUniformExamples, pi_uniform_univ, uniform_finset_univ_apply]

private theorem trueError_cube_eq_error (f h : (Fin n → Bool) → Bool) :
    trueError cubeLaw f h =
      error ((Measure.uniformOfFinset Finset.univ).map (fun x => (x, f x))) h :=
  trueError_eq_error_map _ Measurable.of_discrete h MeasurableSet.of_discrete

private theorem uniform_failure_eq (A : Learner (Fin n → Bool) Bool m)
    (f : (Fin n → Bool) → Bool) (ε : ℝ≥0) :
    Measure.pi (fun _ : Fin m => cubeLaw)
        {s : Fin m → Fin n → Bool |
          (ε : ℝ≥0∞) < trueError cubeLaw f (A fun j => (s j, f (s j)))} =
      Measure.pi (fun _ : Fin m => Measure.map (fun x => (x, f x)) cubeLaw)
        {S | (ε : ℝ≥0∞) < error (Measure.map (fun x => (x, f x)) cubeLaw) (A S)} := by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
  let g : (Fin n → Bool) → (Fin n → Bool) × Bool := fun x => (x, f x)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_univ
  have hg : Measurable g := Measurable.of_discrete
  have hprod := Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => g)
    (fun _ => hg.aemeasurable)
  change _ = Measure.pi (fun _ : Fin m => μ.map g) _
  rw [← hprod, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simp only [trueError_cube_eq_error]
  rfl

/-- **Equivalence to CSLib's realizable uniform PAC predicate.** For accuracy and confidence
parameters in `(0,1)`, some fixed learner passes the uniform-example test exactly when
CSLib's PAC predicate holds for the family of uniform input distributions labeled by
concepts in `C`. As each such distribution has a target in `C`, the optimal error is zero. -/
theorem exists_learnsUniformExamples_iff_isPACLearnerFor
    (C : ConceptClass (Fin n → Bool) Bool) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    (∃ A : Learner (Fin n → Bool) Bool m, LearnsUniformExamples A C ε.val δ.val) ↔
      IsPACLearnerFor m ε δ C (Set.range fun f : C =>
        (Measure.uniformOfFinset Finset.univ).map (fun x => (x, f.val x))) := by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
  let : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_univ
  have hopt {f : (Fin n → Bool) → Bool} (hf : f ∈ C) :
      optimalError (μ.map (fun x => (x, f x))) C = 0 := by
    apply optimalError_eq_zero_of_mem_realizableFamily
    exact map_graph_mem_realizableFamily μ Measurable.of_discrete hf MeasurableSet.of_discrete
      (by simp [trueError])
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    rintro _ _ ⟨⟨f, hf⟩, rfl⟩
    have h := hA f hf
    rw [uniform_failure_eq] at h
    rwa [hopt hf, zero_add]
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    intro f hf
    have h := hA (μ.map fun x => (x, f x)) (Set.mem_range_self (⟨f, hf⟩ : C))
    rw [hopt hf, zero_add] at h
    rw [uniform_failure_eq]
    exact h

end Cslib.MachineLearning.PACLearning
