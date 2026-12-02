/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Uniform
import CSLibExt.MachineLearning.PACLearning.Occam

/-!
# Learning from uniform random examples

For a supplied deterministic CSLib learner, test the probability of error strictly above the
threshold on an independent uniform sample labeled by the target. The hypothesis is not
required to belong to the concept class. At a fixed dimension and sample size this is exactly
the realizable uniform specialization of CSLib's PAC model, whose learner is existentially
quantified.

## References

* Nathan Linial, Yishay Mansour, and Noam Nisan, *Constant Depth Circuits, Fourier Transform,
  and Learnability*, Journal of the ACM 40 (1993), 607–620, §4, pp. 615–616.
* Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, §3.4.
-/

public section

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

variable {n m : ℕ}

/-- **Uniform prediction error.** The probability that the Boolean hypothesis `h` disagrees
with `f` on an independent uniform input from the `n`-dimensional Boolean cube. When `n = 0`
there is one input (the empty vector). See Linial, Mansour, and Nisan (1993), §4. -/
noncomputable def uniformError (f h : (Fin n → Bool) → Bool) : ℝ≥0∞ :=
  trueError (Measure.uniformOfFinset Finset.univ) f h

/-- **Learning from uniform random examples.** For each target `f` in `C`, draw `m`
independent uniform Boolean `n`-vectors (with replacement), label each by `f`, and apply
the fixed learner `A`. Its hypothesis has uniform error strictly greater than `ε` with
probability at most `δ`. At `m = 0` the sample is the unique empty sequence. The formula
includes the endpoint values of the nonnegative parameters; `1 - δ` is the confidence
when `δ ≤ 1`. See Linial, Mansour, and Nisan (1993), §4, pp. 615–616. -/
def LearnsUniformExamples (A : Learner (Fin n → Bool) Bool m)
    (C : ConceptClass (Fin n → Bool) Bool) (ε δ : ℝ≥0) : Prop :=
  ∀ f ∈ C, Measure.pi (fun _ : Fin m => Measure.uniformOfFinset Finset.univ)
    {s : Fin m → Fin n → Bool | (ε : ℝ≥0∞) < uniformError f (A fun j => (s j, f (s j)))} ≤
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

/-- **Counting uniform prediction errors.** Divide the number of disagreements by `2 ^ n`. -/
theorem uniformError_eq_count (f h : (Fin n → Bool) → Bool) :
    uniformError f h = ({x | h x ≠ f x}.ncard : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  simp [uniformError, trueError, uniform_finset_univ_apply]

private theorem pi_uniform_univ (m n : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n → Bool)) := by
  let := isProbabilityMeasure_uniform_univ (X := Fin n → Bool)
  apply Measure.ext_of_singleton
  intro s
  simp [Measure.pi_singleton, Measure.uniformOfFinset_apply_singleton, ← ENNReal.inv_pow]

/-- **Counting failed samples.** Each ordered input sample has the same mass, namely
`1 / (2 ^ n) ^ m`. The bound is on the fraction of samples with error strictly above `ε`. -/
theorem learnsUniformExamples_iff_count (A : Learner (Fin n → Bool) Bool m)
    (C : ConceptClass (Fin n → Bool) Bool) (ε δ : ℝ≥0) :
    LearnsUniformExamples A C ε δ ↔
      ∀ f ∈ C, ({s : Fin m → Fin n → Bool |
        (ε : ℝ≥0∞) < uniformError f (A fun j => (s j, f (s j)))}.ncard : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ n) ^ m ≤ (δ : ℝ≥0∞) := by
  simp [LearnsUniformExamples, pi_uniform_univ, uniform_finset_univ_apply]

private theorem uniformError_eq_error (f h : (Fin n → Bool) → Bool) :
    uniformError f h =
      error ((Measure.uniformOfFinset Finset.univ).map (fun x => (x, f x))) h :=
  trueError_eq_error_map _ Measurable.of_discrete h MeasurableSet.of_discrete

private theorem uniform_failure_eq (A : Learner (Fin n → Bool) Bool m)
    (f : (Fin n → Bool) → Bool) (ε : ℝ≥0) :
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset Finset.univ)
        {s : Fin m → Fin n → Bool | (ε : ℝ≥0∞) < uniformError f (A fun j => (s j, f (s j)))} =
      Measure.pi (fun _ : Fin m => (Measure.uniformOfFinset Finset.univ).map (fun x => (x, f x)))
        {S | (ε : ℝ≥0∞) < error ((Measure.uniformOfFinset Finset.univ).map
          (fun x => (x, f x))) (A S)} := by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Bool))
  let g : (Fin n → Bool) → (Fin n → Bool) × Bool := fun x => (x, f x)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_univ
  have hg : Measurable g := Measurable.of_discrete
  have hprod := Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => g)
    (fun _ => hg.aemeasurable)
  change _ = Measure.pi (fun _ : Fin m => μ.map g) _
  rw [← hprod, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simp only [uniformError_eq_error]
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
