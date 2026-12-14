/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.RandomStrotz
public import Mathlib.Probability.Kernel.Basic

/-!
# Tests for random Strotz representations

The best elements of a singleton menu, the random Strotz value of a singleton menu, reflexivity of
the comparisons, the decomposition of a point mass, and a random Strotz representation of a
preference given by a point-mass measure.
-/

@[expose] public section

namespace DomainsTest.Economics.RandomStrotz

open MeasureTheory ProbabilityTheory Domains.Economics.RandomStrotz
open MathlibExt.Economics.PreferenceRelation (StrictPref)
open MathlibExt.Economics.ExpectedUtility (expectedUtility)
open Convexity

noncomputable section

/-- The best elements of a singleton menu are its one lottery. -/
theorem bestSet_singleton {Z : Type*} [Fintype Z] (w : Z → ℝ) (α : StdSimplex ℝ Z) :
    bestSet w (Menu.singleton α) = {α} := by
  ext β
  simp only [bestSet, Menu.singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro rfl
    exact ⟨rfl, le_rfl⟩

/-- The random Strotz value of a singleton menu is the expected utility of its lottery. -/
theorem rsValue_singleton {Z : Type*} [Fintype Z] (u : Z → ℝ) (μ : ProbabilityMeasure (Z → ℝ))
    (α : StdSimplex ℝ Z) : rsValue u μ (Menu.singleton α) = expectedUtility u α := by
  simp [rsValue, bestSet_singleton]

/-- First-order stochastic dominance is reflexive. -/
theorem fosd_refl (ν : Measure ℝ) : FOSD ν ν := fun _ => le_rfl

/-- Every preference is more temptation averse than itself. -/
theorem moreTemptationAverse_refl {Z : Type*} [Fintype Z] (R : Menu Z → Menu Z → Prop) :
    MoreTemptationAverse R R :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h⟩

/-- A point mass at `w = v √(1 - A²) + A u` is decomposed along `u` with the direction `v` and the
intensity `A`. -/
theorem isDecomposition_dirac {Z : Type*} [Fintype Z] (u w : Z → ℝ)
    (v : temptationDirections u) (A : ℝ) (hA : A ∈ Set.Icc (-1 : ℝ) 1)
    (hw : Real.sqrt (1 - A ^ 2) • (v : Z → ℝ) + A • u = w) :
    IsDecomposition u (Measure.dirac w) (Measure.dirac v)
      (Kernel.const _ (Measure.dirac A)) := by
  refine ⟨fun v' => ?_, fun E hE => ?_⟩
  · simp [hA]
  · subst hw
    rw [lintegral_dirac]
    simp [Measure.dirac_apply, Set.indicator]

/-- A point mass with such a decomposition conditionally dominates itself. -/
theorem conditionallyDominates_dirac {Z : Type*} [Fintype Z] (u w : Z → ℝ)
    (v : temptationDirections u) (A : ℝ) (hA : A ∈ Set.Icc (-1 : ℝ) 1)
    (hw : Real.sqrt (1 - A ^ 2) • (v : Z → ℝ) + A • u = w) :
    ConditionallyDominates u (Measure.dirac w) (Measure.dirac w) :=
  ⟨Measure.dirac v, inferInstance, Kernel.const _ (Measure.dirac A),
    Kernel.const _ (Measure.dirac A), inferInstance, inferInstance,
    isDecomposition_dirac u w v A hA hw, isDecomposition_dirac u w v A hA hw,
    Filter.Eventually.of_forall fun _ => fosd_refl _⟩

/-- The utility of the second prize minus that of the first, on two prizes. -/
def uBool : Bool → ℝ := fun b => if b then 1 else 0

/-- The temptation to the first prize. -/
def wBool : Bool → ℝ := fun b => if b then 0 else 1

/-- The point mass at the temptation `wBool`. -/
def pointMass : ProbabilityMeasure (Bool → ℝ) := ⟨Measure.dirac wBool, inferInstance⟩

/-- The preference given by the random Strotz value of `(uBool, pointMass)`. -/
def pref (x y : Menu Bool) : Prop :=
  rsValue uBool pointMass y ≤ rsValue uBool pointMass x

/-- The pair `(uBool, pointMass)` is a random Strotz representation of `pref`. -/
theorem isRandomStrotzRepresentation_pref :
    IsRandomStrotzRepresentation pref uBool pointMass where
  u_nontrivial := by
    rintro ⟨c, hc⟩
    have h1 := hc true
    have h0 := hc false
    simp [uBool] at h1 h0
    linarith
  mu_nontrivial := by
    rw [show ((pointMass : ProbabilityMeasure (Bool → ℝ)) : Measure (Bool → ℝ)) =
      Measure.dirac wBool from rfl, Measure.dirac_apply]
    have : wBool ∉ {w : Bool → ℝ | IsTrivialEU w} := by
      rintro ⟨c, hc⟩
      have h1 := hc true
      have h0 := hc false
      simp [wBool] at h1 h0
      linarith
    simp [Set.indicator_of_notMem this]
  represents _ _ := Iff.rfl

end

end DomainsTest.Economics.RandomStrotz
