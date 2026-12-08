/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Equiv.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic

set_option autoImplicit false
@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.NonadditiveModelWanted

abbrev StructuralFunction {L : ℕ} (A : Set (Fin L → ℝ)) (E : Set ℝ) :=
  {m : A × E → ℝ // Continuous m ∧ ∀ x : A, StrictMono (fun e : E => m (x, e))}

def inverseFunction {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (m : StructuralFunction A E) (x : A) (y : ℝ) : Option E := by
  classical
  exact if hy : y ∈ Set.range (fun e : E => m.val (x, e)) then
    some ((Equiv.ofInjective (fun e : E => m.val (x, e))
      (m.property.2 x).injective).symm ⟨y, hy⟩)
  else none

theorem inverseRecovery {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (m : StructuralFunction A E) (x : A) (e : E) (y : ℝ) :
    inverseFunction m x y = some e ↔ y = m.val (x, e) := by
  classical
  constructor
  · intro h
    unfold inverseFunction at h
    split_ifs at h with hy
    · have he := Option.some.inj h
      have hr := Equiv.apply_ofInjective_symm (m.property.2 x).injective ⟨y, hy⟩
      rw [he] at hr
      exact hr.symm
  · intro h
    subst y
    simp [inverseFunction, Equiv.ofInjective_symm_apply]

theorem independentCoordinates {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (μX : ProbabilityMeasure A) (με : ProbabilityMeasure E) :
    IndepFun (fun p : A × E => p.1) (fun p : A × E => p.2)
      ((μX : Measure A).prod (με : Measure E)) :=
  indepFun_prod measurable_id measurable_id

def observableLaw {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (μX : ProbabilityMeasure A) (m : StructuralFunction A E)
    (με : ProbabilityMeasure E) : Measure (ℝ × (Fin L → ℝ)) :=
  ((μX : Measure A).prod (με : Measure E)).map (fun p : A × E => (m.val p, p.1.val))

def Identified {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (μX : ProbabilityMeasure A) (ℳ : Set (StructuralFunction A E))
    (Γ : Set (ProbabilityMeasure E)) (m : StructuralFunction A E)
    (με : ProbabilityMeasure E) : Prop :=
  m ∈ ℳ ∧ με ∈ Γ ∧
    ∀ m' ∈ ℳ, ∀ με' ∈ Γ,
      observableLaw μX m' με' = observableLaw μX m με → m' = m ∧ με' = με

def ObservationallyEquivalent {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (μX : ProbabilityMeasure A) (Γ : Set (ProbabilityMeasure E))
    (m₁ m₂ : StructuralFunction A E) : Prop :=
  ∃ με₁ ∈ Γ, ∃ με₂ ∈ Γ, observableLaw μX m₁ με₁ = observableLaw μX m₂ με₂

def InverseObservationallyEquivalent {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (μX : ProbabilityMeasure A) (Γ : Set (ProbabilityMeasure E))
    (v₁ v₂ : A → ℝ → Option E) : Prop :=
  ∃ m₁ m₂ : StructuralFunction A E,
    v₁ = inverseFunction m₁ ∧ v₂ = inverseFunction m₂ ∧
      ObservationallyEquivalent μX Γ m₁ m₂

structure ModelData {L : ℕ} (A : Set (Fin L → ℝ)) (E : Set ℝ) where
  covariateLaw : ProbabilityMeasure A
  unobservableLaw : ProbabilityMeasure E
  structuralFunction : StructuralFunction A E

def ModelConditions {L : ℕ} {A : Set (Fin L → ℝ)} {E : Set ℝ}
    (d : ModelData A E) : Prop :=
  ((d.covariateLaw : Measure A).map (fun x : A => x.val)).support = A ∧
    ((d.unobservableLaw : Measure E).map (fun e : E => e.val)).support = E ∧
    ∃ fX : (Fin L → ℝ) → ℝ, ContinuousOn fX A ∧ (∀ x, 0 ≤ fX x) ∧
      (∀ x ∉ A, fX x = 0) ∧
      (d.covariateLaw : Measure A).map (fun x : A => x.val) =
        volume.withDensity (fun x => ENNReal.ofReal (fX x))

structure DefinitionInterface {L : ℕ} (A : Set (Fin L → ℝ)) (E : Set ℝ) where
  models : Set (ModelData A E)
  models_eq : models = {d | ModelConditions d}
  observables : ProbabilityMeasure A → StructuralFunction A E →
    ProbabilityMeasure E → Measure (ℝ × (Fin L → ℝ))
  observables_eq : observables = observableLaw
  inverse : StructuralFunction A E → A → ℝ → Option E
  inverse_eq : inverse = inverseFunction
  identified : ProbabilityMeasure A → Set (StructuralFunction A E) →
    Set (ProbabilityMeasure E) → StructuralFunction A E → ProbabilityMeasure E → Prop
  identified_eq : identified = Identified
  equivalent : ProbabilityMeasure A → Set (ProbabilityMeasure E) →
    StructuralFunction A E → StructuralFunction A E → Prop
  equivalent_eq : equivalent = ObservationallyEquivalent
  inverseEquivalent : ProbabilityMeasure A → Set (ProbabilityMeasure E) →
    (A → ℝ → Option E) → (A → ℝ → Option E) → Prop
  inverseEquivalent_eq : inverseEquivalent = InverseObservationallyEquivalent

/-- The nonadditive model `Y = m(X, ε)`, as a class of admissible model data together
with its observable-law, inverse, identification, and observational-equivalence definitions.
No admissible model is required to exist for arbitrary supports `A ⊆ ℝᴸ` and `E ⊆ ℝ`.
The equality fields specify every component of the definition interface.

The probability laws have ambient topological supports exactly `A` and `E`.
The covariate density is nonnegative, continuous on `A`, zero off `A`, and gives the
ambient covariate law by Lebesgue density. The structural function is jointly continuous
on `A × E` and strictly increasing in `ε`. The coordinates of the product law represent
`X` and `ε`; `independentCoordinates` proves independence from this construction.
Only the pushforward law of `(m(X, ε), X)` is observable.

The inverse has values `some ε` on the fixed-`x` image `m(x, E)` and `none` outside it;
`inverseRecovery` proves `v(x, y) = some ε ↔ y = m(x, ε)` from strict monotonicity.
These two proved facts are consequences of the constructions, not model assumptions.

The covariate law is fixed when comparing candidate pairs. `ℳ` is a set of continuous,
strictly increasing structural functions and `Γ` a set of probability laws on `E`.
Identification means membership and uniqueness of the pair among candidates producing
the same observable law. Observational equivalence permits different laws in `Γ`;
inverse equivalence uses the corresponding forward functions.

Source: R. L. Matzkin, "Nonparametric estimation of nonadditive random functions",
Econometrica 71(5):1339–1375 (2003), Section 2, model (2.1) and the definitions of
identification and observational equivalence; https://doi.org/10.1111/1468-0262.00452. -/
def_wanted nonadditiveModel (L : ℕ) (A : Set (Fin L → ℝ)) (E : Set ℝ) :
  DefinitionInterface A E

end WantedExt.Economics.NonadditiveModelWanted
