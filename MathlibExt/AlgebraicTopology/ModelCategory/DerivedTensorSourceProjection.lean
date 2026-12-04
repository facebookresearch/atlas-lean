/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCoherence

/-!
# The original weak projection as a constructed lax monoidal functor

The current derived tensor producer constructs the monoidal localization
from the original source tensor criteria and selected cofibrant replacement.
Its full q tensor maps define the lax tensor comparison on arbitrary objects.
The source unit, associator and naturality equations prove every lax monoidal
law. Only the comparison on two cofibrant factors is asserted invertible.

Neither the target monoidal structure nor a lax projection or coherence
dictionary is an input. Native source tensor criteria remain a separate
model-axiom producer requirement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Functor MonoidalCategory

namespace HomotopicalAlgebra.DerivedTensorSource.MonoidalHo

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]
  (d : CofibrantReplacementData (C := C))

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

/-- The original q tensor maps and proved source coherence construct the actual lax projection. -/
@[instance_reducible]
def projectionLaxMonoidal :
    letI : MonoidalCategory Ho := monoidalCategory d
    (π).LaxMonoidal := by
  let : MonoidalCategory Ho := monoidalCategory d
  exact
    { ε := 𝟙 _
      μ := ordinaryComparison d
      μ_natural_left f Y := ordinaryComparison_naturality_left d f Y
      μ_natural_right X f := ordinaryComparison_naturality_right d X f
      associativity X Y Z := by
        change ((tensor d).map (ordinaryComparison d X Y)).app ((π).obj Z) ≫
            ordinaryComparison d (X ⊗ Y) Z ≫ (π).map (α_ X Y Z).hom =
          (((derivedAssociator d).hom.app ((π).obj X)).app ((π).obj Y)).app ((π).obj Z) ≫
            ((tensor d).obj ((π).obj X)).map (ordinaryComparison d Y Z) ≫
              ordinaryComparison d X (Y ⊗ Z)
        simpa only [leftOrdinaryComparison, rightOrdinaryComparison, Category.assoc] using
          (derivedAssociator_ordinaryComparison d X Y Z).symm
      left_unitality X := by
        simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
        change (derivedLeftUnitor d).hom.app ((π).obj X) =
          ordinaryComparison d (𝟙_ C) X ≫ (π).map (λ_ X).hom
        exact derivedLeftUnitor_hom_source d X
      right_unitality X := by
        simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        change (derivedRightUnitor d).hom.app ((π).obj X) =
          ordinaryComparison d X (𝟙_ C) ≫ (π).map (ρ_ X).hom
        exact derivedRightUnitor_hom_source d X }

/-- The target unit and source projected unit are the same original object. -/
theorem projection_unit_eq :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI := projectionLaxMonoidal d
    Functor.LaxMonoidal.ε (π) = 𝟙 ((π).obj (𝟙_ C)) :=
  rfl

/-- The whole arbitrary-endpoint tensorator retains both original q maps. -/
theorem projection_tensor_eq (X Y : C) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI := projectionLaxMonoidal d
    Functor.LaxMonoidal.μ (π) X Y =
      (comparison d X Y).hom ≫ (π).map (d.q.app X ⊗ₘ d.q.app Y) :=
  rfl

/-- The same tensorator is invertible at the two actual cofibrant factors. -/
theorem projection_tensor_isIso (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI := projectionLaxMonoidal d
    IsIso (Functor.LaxMonoidal.μ (π) X Y) := by
  let : MonoidalCategory Ho := monoidalCategory d
  let : (π).LaxMonoidal := projectionLaxMonoidal d
  change IsIso (ordinaryComparison d X Y)
  rw [ordinaryComparison_cofibrant]
  infer_instance

/-- Normality of the unit comparison is earned from its actual identity construction. -/
theorem projection_unit_isIso :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI := projectionLaxMonoidal d
    IsIso (Functor.LaxMonoidal.ε (π)) := by
  let : MonoidalCategory Ho := monoidalCategory d
  let : (π).LaxMonoidal := projectionLaxMonoidal d
  change IsIso (𝟙 ((π).obj (𝟙_ C)))
  infer_instance

end HomotopicalAlgebra.DerivedTensorSource.MonoidalHo
