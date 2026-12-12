/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # The Aumann–Shapley value of non-atomic games -/

@[expose] public section

namespace WantedExt.GameTheory.AumannShapleyValueWanted

variable {I : Type*} [MeasurableSpace I]

/-- **Variation norm** `‖v‖ = sup Σ |v(Sⱼ) - v(Sⱼ₋₁)|` over finite chains
`∅ = S₀ ⊆ S₁ ⊆ ⋯ ⊆ Sₖ = I` of coalitions (an extended real). Source: R. J. Aumann and
L. S. Shapley, *Values of Non-Atomic Games*, Princeton University Press (1974),
https://doi.org/10.1515/9781400867080. -/
noncomputable def variationNorm (v : Set I → ℝ) : ENNReal :=
  ⨆ (k : ℕ) (S : Fin (k + 1) → Set I)
    (_ : Monotone S ∧ S 0 = ∅ ∧ S (Fin.last k) = Set.univ ∧ ∀ j, MeasurableSet (S j)),
    ENNReal.ofReal (∑ j : Fin k, |v (S j.succ) - v (S j.castSucc)|)

/-- **Non-atomic finite measure** (a member of `NA⁺`). Source: Aumann–Shapley (1974),
https://doi.org/10.1515/9781400867080. -/
def IsNonatomicFinite (μ : MeasureTheory.Measure I) : Prop :=
  MeasureTheory.IsFiniteMeasure μ ∧ MeasureTheory.NoAtoms μ

/-- **The space `pNA`**: games `v` with `v ∅ = 0` and finite variation that are limits in the
variation norm of linear combinations of powers `μᵖ` (`p ≥ 1`) of non-atomic finite measures.
Source: Aumann–Shapley (1974), https://doi.org/10.1515/9781400867080. -/
def pNA (I : Type*) [MeasurableSpace I] : Set (Set I → ℝ) :=
  {v | v ∅ = 0 ∧ variationNorm v < ⊤ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (k : ℕ) (a : Fin k → ℝ) (μ : Fin k → MeasureTheory.Measure I) (p : Fin k → ℕ),
      (∀ j, IsNonatomicFinite (μ j) ∧ 1 ≤ p j) ∧
      variationNorm (fun S => v S - ∑ j, a j * (μ j S).toReal ^ p j) < ENNReal.ofReal ε}

/-- **Agreement on coalitions**: equality on measurable sets. Source: Aumann–Shapley (1974),
https://doi.org/10.1515/9781400867080. -/
def EqOnCoalitions (v w : Set I → ℝ) : Prop :=
  ∀ S, MeasurableSet S → v S = w S

/-- **Action of an automorphism** `(θ_* v)(S) = v(θ(S))`. Source: Aumann–Shapley (1974),
https://doi.org/10.1515/9781400867080. -/
def pushGame (θ : MeasurableEquiv I I) (v : Set I → ℝ) : Set I → ℝ :=
  fun S => v (θ '' S)

/-- **Monotonic game**: `v S ≤ v T` for coalitions `S ⊆ T`. Source: Aumann–Shapley (1974),
https://doi.org/10.1515/9781400867080. -/
def IsMonotonicGame (v : Set I → ℝ) : Prop :=
  ∀ S T, MeasurableSet S → MeasurableSet T → S ⊆ T → v S ≤ v T

/-- **Bounded finitely additive game** (a member of `FA`). Source: Aumann–Shapley (1974),
https://doi.org/10.1515/9781400867080. -/
def IsBoundedFinitelyAdditive (v : Set I → ℝ) : Prop :=
  v ∅ = 0 ∧ (∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T →
    v (S ∪ T) = v S + v T) ∧ ∃ B, ∀ S, MeasurableSet S → |v S| ≤ B

/-- **Value on `pNA`**: a map into `FA` that is linear, symmetric
(`φ(θ_* v) = θ_*(φ v)`), positive (monotonic games have monotonic values) and efficient
(`(φ v)(I) = v(I)`). Source: Aumann–Shapley (1974), https://doi.org/10.1515/9781400867080. -/
def IsValue (φ : (Set I → ℝ) → Set I → ℝ) : Prop :=
  (∀ v ∈ pNA I, IsBoundedFinitelyAdditive (φ v)) ∧
    (∀ v ∈ pNA I, ∀ w ∈ pNA I, ∀ a b : ℝ,
      EqOnCoalitions (φ (fun S => a * v S + b * w S)) (fun S => a * φ v S + b * φ w S)) ∧
    (∀ θ : MeasurableEquiv I I, ∀ v ∈ pNA I,
      EqOnCoalitions (φ (pushGame θ v)) (pushGame θ (φ v))) ∧
    (∀ v ∈ pNA I, IsMonotonicGame v → IsMonotonicGame (φ v)) ∧
    ∀ v ∈ pNA I, φ v Set.univ = v Set.univ

/-- **Aumann–Shapley value of non-atomic games.** Let `(I, 𝒞)` be isomorphic to the unit
interval with its Borel sets. There is a unique value `φ` on `pNA`; it maps `pNA` into `NA`
(a difference of two non-atomic finite measures) with `‖φ v‖ ≤ ‖v‖`. For
non-atomic probability measures `μ₁, …, μₖ` and `f` continuously differentiable on an open
neighborhood of the range of `μ = (μ₁, …, μₖ)` with `f 0 = 0`, the game `f ∘ μ` lies in `pNA`
and satisfies the diagonal formula
`(φ v)(S) = ∫₀¹ Σⱼ ∂ⱼ f(t, …, t) μⱼ(S) dt`. Source: R. J. Aumann and L. S. Shapley, *Values of
Non-Atomic Games*, Princeton University Press (1974),
https://doi.org/10.1515/9781400867080. -/
public theorem_wanted aumann_shapley_value (I : Type*) [MeasurableSpace I] :
    Nonempty (MeasurableEquiv I (Set.Icc (0 : ℝ) 1)) →
    ∃ φ : (Set I → ℝ) → Set I → ℝ, IsValue φ ∧
      (∀ ψ : (Set I → ℝ) → Set I → ℝ, IsValue ψ → ∀ v ∈ pNA I, EqOnCoalitions (ψ v) (φ v)) ∧
      (∀ v ∈ pNA I, (∃ μ₁ μ₂ : MeasureTheory.Measure I, IsNonatomicFinite μ₁ ∧
          IsNonatomicFinite μ₂ ∧ EqOnCoalitions (φ v) (fun S => (μ₁ S).toReal - (μ₂ S).toReal)) ∧
        variationNorm (φ v) ≤ variationNorm v) ∧
      ∀ (k : ℕ) (μ : Fin k → MeasureTheory.Measure I) (f : (Fin k → ℝ) → ℝ),
        (∀ j, MeasureTheory.IsProbabilityMeasure (μ j) ∧ MeasureTheory.NoAtoms (μ j)) →
        (∃ U : Set (Fin k → ℝ), IsOpen U ∧
          (∀ S, MeasurableSet S → (fun j => (μ j S).toReal) ∈ U) ∧ ContDiffOn ℝ 1 f U) →
        f 0 = 0 →
        (fun S => f (fun j => (μ j S).toReal)) ∈ pNA I ∧
          ∀ S, MeasurableSet S → φ (fun S' => f (fun j => (μ j S').toReal)) S =
            intervalIntegral (fun t => ∑ j, fderiv ℝ f (fun _ => t) (Pi.single j 1) *
              (μ j S).toReal) 0 1 MeasureTheory.volume

end WantedExt.GameTheory.AumannShapleyValueWanted
