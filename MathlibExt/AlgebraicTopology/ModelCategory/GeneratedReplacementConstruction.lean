/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedFunctorialReplacements
public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedArrowFactorizations
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Complete replacement data from the original functorial factors

The actual cofibration and fibration factories construct the full Q/R data
and every original natural comparison. Conventional generation specializes
the same interface with its literal fixed-cardinal factories and maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w uC vC

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.GeneratedFunctorialReplacements

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

/-- Actual chosen functorial factors and their complete replacement data. -/
structure Data where
  /-- The full supplied cofibration factorization record on every Arrow. -/
  cofibrantFactor : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)
  /-- The full supplied fibration factorization record on every Arrow. -/
  fibrantFactor : FunctorialFactorizationData (trivialCofibrations C) (fibrations C)
  /-- The complete chosen cofibrant replacement functor. -/
  Q : C ⥤ C
  /-- The complete chosen fibrant replacement functor. -/
  R : C ⥤ C
  /-- The full original initial factor arrow into Q. -/
  qInitial : (Functor.const C).obj (⊥_ C) ⟶ Q
  /-- The full original natural weak Q counit. -/
  q : Q ⟶ 𝟭 C
  /-- The full original natural weak R unit. -/
  r : 𝟭 C ⟶ R
  /-- The full original terminal factor arrow out of R. -/
  rTerminal : R ⟶ (Functor.const C).obj (⊤_ C)
  /-- The same initial factor arrows recover every original initial map. -/
  q_fac : qInitial ≫ q = CofibrantReplacementData.initialMap
  /-- The same terminal factor arrows recover every original terminal map. -/
  r_fac : r ≫ rTerminal = FibrantReplacementData.terminalMap
  /-- All Q objects are actually cofibrant. -/
  q_cofibrant (X : C) : IsCofibrant (Q.obj X)
  /-- All R objects are actually fibrant. -/
  r_fibrant (X : C) : IsFibrant (R.obj X)
  /-- The original Q counit is a trivial fibration at every object. -/
  q_trivialFibration (X : C) : trivialFibrations C (q.app X)
  /-- The original R unit is a trivial cofibration at every object. -/
  r_trivialCofibration (X : C) : trivialCofibrations C (r.app X)
  /-- Q preserves all original weak equivalences. -/
  q_map_weak {X Y : C} (f : X ⟶ Y) : weakEquivalences C f → weakEquivalences C (Q.map f)
  /-- R preserves all original weak equivalences. -/
  r_map_weak {X Y : C} (f : X ⟶ Y) : weakEquivalences C f → weakEquivalences C (R.map f)

section FactorFactories

variable {B : Type uC} [Category.{vC} B] [ModelCategory B]
  (Fc : FunctorialFactorizationData (cofibrations B) (trivialFibrations B))
  (Ff : FunctorialFactorizationData (trivialCofibrations B) (fibrations B))

/-- The two actual functorial factories construct complete replacement data in any model category.
-/
def replacementsOfFactors : GeneratedFunctorialReplacements.Data (C := B) where
  cofibrantFactor := Fc
  fibrantFactor := Ff
  Q := (CofibrantReplacementData.initialFactory Fc).Z
  R := (FibrantReplacementData.terminalFactory Ff).Z
  qInitial := (CofibrantReplacementData.initialFactory Fc).i
  q := (CofibrantReplacementData.initialFactory Fc).p
  r := (FibrantReplacementData.terminalFactory Ff).i
  rTerminal := (FibrantReplacementData.terminalFactory Ff).p
  q_fac := (CofibrantReplacementData.initialFactory Fc).fac
  r_fac := (FibrantReplacementData.terminalFactory Ff).fac
  q_cofibrant := (CofibrantReplacementData.ofFunctorialFactorization Fc).q_cofibrant
  r_fibrant := (FibrantReplacementData.ofFunctorialFactorization Ff).r_fibrant
  q_trivialFibration := (CofibrantReplacementData.ofFunctorialFactorization Fc).q_trivialFibration
  r_trivialCofibration := (FibrantReplacementData.ofFunctorialFactorization Ff).r_trivialCofibration
  q_map_weak := (CofibrantReplacementData.ofFunctorialFactorization Fc).q_map_weak
  r_map_weak := (FibrantReplacementData.ofFunctorialFactorization Ff).r_map_weak

/-- Both original whole factor records survive in the constructed data. -/
theorem replacementsOfFactors_factors :
    (replacementsOfFactors Fc Ff).cofibrantFactor = Fc ∧
      (replacementsOfFactors Fc Ff).fibrantFactor = Ff := ⟨rfl, rfl⟩

/-- The actual initial-factor middle functor is the constructed Q, on objects and all maps. -/
theorem replacementsOfFactors_Q :
    (replacementsOfFactors Fc Ff).Q = (CofibrantReplacementData.initialFactory Fc).Z := rfl

/-- The actual terminal-factor middle functor is the constructed R, on objects and all maps. -/
theorem replacementsOfFactors_R :
    (replacementsOfFactors Fc Ff).R = (FibrantReplacementData.terminalFactory Ff).Z := rfl

/-- Each whole original initial square retains the actual factory's Q middle map. -/
theorem replacementsOfFactors_Q_map {X Y : B} (a : X ⟶ Y) :
    (replacementsOfFactors Fc Ff).Q.map a =
      Fc.Z.map (Arrow.homMk (𝟙 (⊥_ B)) a (by simp [CofibrantReplacementData.initialMap])) :=
        rfl

/-- Each whole original terminal square retains the actual factory's R middle map. -/
theorem replacementsOfFactors_R_map {X Y : B} (a : X ⟶ Y) :
    (replacementsOfFactors Fc Ff).R.map a =
      Ff.Z.map (Arrow.homMk a (𝟙 (⊤_ B)) (by simp [FibrantReplacementData.terminalMap])) :=
        rfl

end FactorFactories

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]

/-- Actual conventional generation constructs all complete functorial factors and replacements. -/
def fromGeneration (d : CofibrantGenerationData C κ) : Data (C := C) where
  cofibrantFactor := GeneratedArrowFactorizations.cofibrant d
  fibrantFactor := GeneratedArrowFactorizations.fibrant d
  Q := (CofibrantReplacementData.fromGeneration d).Q
  R := (FibrantReplacementData.fromGeneration d).R
  qInitial := (CofibrantReplacementData.initialFactory d.cofibrantFactorizationData).i
  q := (CofibrantReplacementData.fromGeneration d).q
  r := (FibrantReplacementData.fromGeneration d).r
  rTerminal := (FibrantReplacementData.terminalFactory d.fibrantFactorizationData).p
  q_fac := (CofibrantReplacementData.initialFactory d.cofibrantFactorizationData).fac
  r_fac := (FibrantReplacementData.terminalFactory d.fibrantFactorizationData).fac
  q_cofibrant := (CofibrantReplacementData.fromGeneration d).q_cofibrant
  r_fibrant := (FibrantReplacementData.fromGeneration d).r_fibrant
  q_trivialFibration := (CofibrantReplacementData.fromGeneration d).q_trivialFibration
  r_trivialCofibration := (FibrantReplacementData.fromGeneration d).r_trivialCofibration
  q_map_weak := (CofibrantReplacementData.fromGeneration d).q_map_weak
  r_map_weak := (FibrantReplacementData.fromGeneration d).r_map_weak

/-- Conventional generation supplies complete data without incoming factor/replacement outcomes. -/
theorem constructs (d : CofibrantGenerationData C κ) : Nonempty (Data (C := C)) := ⟨fromGeneration
  d⟩

/-- The complete constructed I factor is the exact original generation factory. -/
theorem fromGeneration_cofibrantFactor (d : CofibrantGenerationData C κ) :
    (fromGeneration d).cofibrantFactor = d.cofibrantFactorizationData := rfl

/-- The complete constructed J factor is the exact original generation factory. -/
theorem fromGeneration_fibrantFactor (d : CofibrantGenerationData C κ) :
    (fromGeneration d).fibrantFactor = d.fibrantFactorizationData := rfl

/-- The complete constructed Q object and morphism functions are the original initial restriction.
-/
theorem fromGeneration_Q (d : CofibrantGenerationData C κ) :
    (fromGeneration d).Q = (CofibrantReplacementData.fromGeneration d).Q := rfl

/-- The complete constructed R object and morphism functions are the original terminal restriction.
-/
theorem fromGeneration_R (d : CofibrantGenerationData C κ) :
    (fromGeneration d).R = (FibrantReplacementData.fromGeneration d).R := rfl

/-- The entire constructed weak counit is the original natural I projection. -/
theorem fromGeneration_q (d : CofibrantGenerationData C κ) :
    (fromGeneration d).q = (CofibrantReplacementData.fromGeneration d).q := rfl

/-- The entire constructed weak unit is the original natural J inclusion. -/
theorem fromGeneration_r (d : CofibrantGenerationData C κ) :
    (fromGeneration d).r = (FibrantReplacementData.fromGeneration d).r := rfl

end HomotopicalAlgebra.GeneratedFunctorialReplacements
