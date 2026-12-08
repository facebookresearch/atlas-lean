/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Economics.TestsUnderWeakConvergenceWanted

abbrev Observation (n T : ℕ) := Fin (n * T) → ℝ

def Test (Ω : Type*) [MeasurableSpace Ω] :=
  {φ : Ω → ℝ // Measurable φ ∧ ∀ x, φ x ∈ Set.Icc 0 1}

def SampleTest (n : ℕ) := (T : ℕ) → Test (Observation n T)

def SampleModel (Θ : Type*) [MeasurableSpace Θ] (n : ℕ) :=
  (T : ℕ) → {κ : Kernel Θ (Observation n T) // IsMarkovKernel κ}

noncomputable def inducedLaw (Θ S : Type*) [MeasurableSpace Θ] [MeasurableSpace S]
    (n : ℕ) (h : (T : ℕ) → Observation n T → S) (m : SampleModel Θ n)
    (T : ℕ) (θ : Θ) : ProbabilityMeasure S :=
  ProbabilityMeasure.map
    (⟨(m T).val θ, (m T).property.isProbabilityMeasure θ⟩ :
      ProbabilityMeasure (Observation n T)) (h T)

structure ProblemClasses (Θ S : Type*) [MeasurableSpace Θ] [MeasurableSpace S] (n : ℕ) where
  limitingLevel : Set (Test S)
  limitingWAP : Test S → ℝ
  limitingPowerConstraint : Set (Test S)
  limitingMomentConstraint : Set (Test S)
  models : Set (SampleModel Θ n)
  sampleWAP : SampleTest n → SampleModel Θ n → ℕ → ℝ
  sampleLevel : Set (SampleTest n)
  samplePowerConstraint : Set (SampleTest n)
  sampleMomentConstraint : Set (SampleTest n)

/-- **Tests under a weak convergence assumption.** The limiting and sample testing problems,
including their weighted average powers, the exact weak-convergence model class, the baseline
asymptotic level class, and the optional power and moment constraints (5), (6), (10), and (11).
Optional constraint classes are imposed by intersection with the corresponding level class.
Null level bounds are written pointwise, equivalently bounding the supremum, with the empty
null set imposing no constraint. Sample size runs through the natural numbers without shifting
`n * T`. To make the Lebesgue integrals precise, the limiting probability family has measurable
Borel-event evaluations and the bounded, almost-everywhere continuous moment functions are
Borel measurable. The reference measure is `P θref`.

Source: U. K. Müller, "Efficient tests under a weak convergence assumption", *Econometrica*
79(2):395–435 (2011), https://doi.org/10.3982/ECTA7793, Sections 2.1–2.4, equations (3)–(11). -/
def_wanted testsUnderWeakConvergence
    (Θ S : Type*) [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (n : ℕ) (Θ₀ Θ₁ : Set Θ) (hcover : Θ₀ ∪ Θ₁ = Set.univ)
    (h : (T : ℕ) → Observation n T → S) (hh : ∀ T, Measurable (h T))
    (P : Θ → ProbabilityMeasure S)
    (hP : ∀ A : Set S, MeasurableSet A → Measurable (fun θ => (P θ : Measure S) A))
    (hP_equiv : ∀ θ η, (P θ : Measure S) ≪ (P η : Measure S))
    (θref : Θ) (α : ℝ) (w : ProbabilityMeasure Θ₁) (π₀ : Θ → ℝ)
    (barΘ₀ : Set Θ) (hbar : barΘ₀ ⊆ Θ₀) (𝓕S : Set (S → ℝ))
    (hfunctions : ∀ f ∈ 𝓕S, Measurable f ∧
      (∃ B : ℝ, ∀ s, |f s| ≤ B) ∧ ∀ᵐ s ∂(P θref : Measure S), ContinuousAt f s) :
    {c : ProblemClasses Θ S n //
      (∀ φ : Test S, φ ∈ c.limitingLevel ↔
        ∀ θ ∈ Θ₀, (∫ s, φ.val s ∂(P θ : Measure S)) ≤ α) ∧
      (∀ φ : Test S, c.limitingWAP φ =
        ∫ θ : Θ₁, (∫ s, φ.val s ∂(P θ.val : Measure S)) ∂(w : Measure Θ₁)) ∧
      (∀ φ : Test S, φ ∈ c.limitingPowerConstraint ↔
        ∀ θ ∈ Θ₁, π₀ θ ≤ ∫ s, φ.val s ∂(P θ : Measure S)) ∧
      (∀ φ : Test S, φ ∈ c.limitingMomentConstraint ↔
        ∀ θ ∈ barΘ₀, ∀ f ∈ 𝓕S,
          (∫ s, (φ.val s - α) * f s ∂(P θ : Measure S)) = 0) ∧
      (∀ m : SampleModel Θ n, m ∈ c.models ↔
        ∀ θ, Tendsto (fun T => inducedLaw Θ S n h m T θ) atTop (𝓝 (P θ))) ∧
      (∀ (φ : SampleTest n) (m : SampleModel Θ n) (T : ℕ), c.sampleWAP φ m T =
        ∫ θ : Θ₁, (∫ y, (φ T).val y ∂((m T).val θ.val)) ∂(w : Measure Θ₁)) ∧
      (∀ φ : SampleTest n, φ ∈ c.sampleLevel ↔
        ∀ m ∈ c.models, ∀ θ ∈ Θ₀,
          Filter.limsup (fun T => ∫ y, (φ T).val y ∂((m T).val θ)) atTop ≤ α) ∧
      (∀ φ : SampleTest n, φ ∈ c.samplePowerConstraint ↔
        ∀ m ∈ c.models, ∀ θ ∈ Θ₁,
          π₀ θ ≤ Filter.liminf (fun T => ∫ y, (φ T).val y ∂((m T).val θ)) atTop) ∧
      (∀ φ : SampleTest n, φ ∈ c.sampleMomentConstraint ↔
        ∀ m ∈ c.models, ∀ θ ∈ barΘ₀, ∀ f ∈ 𝓕S,
          Tendsto (fun T => ∫ y, ((φ T).val y - α) * f (h T y) ∂((m T).val θ))
            atTop (𝓝 0))}

end WantedExt.Economics.TestsUnderWeakConvergenceWanted
