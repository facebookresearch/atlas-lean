/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyPrimaryNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualFunctors

/-!
# Original residual-inclusion and secondary-kernel naturality

The actual residual inclusion commutes with original joint quotient transport.
Primary naturality corestricts the same joint map to the original primary
kernel. The proved secondary kernel charts intertwine those actual maps; their
inverse secondary class square is earned from that chart, with no global left
surjectivity or comparison square supplied as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual residual inclusion is natural for original complex maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, original joint quotient
transport of the residual inclusion equals inclusion of the actual residual quotient image.

Source: actual right-coordinate class naturality and original residual quotient representatives.
-/
theorem jointExactHomologyResidualInclusion_naturality
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyCokernelMap F G r b m (jointExactHomologyResidualInclusion F G r S m q) =
      jointExactHomologyResidualInclusion F G r T m
        (jointExactHomologyResidualMap F G r b m q) := by
  refine Quotient.inductionOn' q ?_
  intro y
  exact jointExactHomologyRightClassMap_naturality F G r b m y

/-- **Original joint quotient maps preserve the actual primary-projection kernel.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, primary naturality sends an
actual primary-zero source class to a primary-zero target class before corestriction.

Source: actual primary-projection naturality and native original left cokernel zero preservation.
-/
def jointExactHomologyPrimaryKernelMap :
    (jointExactHomologyPrimaryProjection F G r S m).ker →ₗ[A]
      (jointExactHomologyPrimaryProjection F G r T m).ker :=
  LinearMap.codRestrict _
    ((jointExactHomologyCokernelMap F G r b m).comp
      (jointExactHomologyPrimaryProjection F G r S m).ker.subtype)
    (fun q => by
      change jointExactHomologyPrimaryProjection F G r T m
        (jointExactHomologyCokernelMap F G r b m q.val) = 0
      rw [jointExactHomologyPrimaryProjection_naturality, q.property, map_zero])

/-- **The actual primary-kernel map retains original joint quotient values.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, its underlying vector is
the actual joint cokernel map of the original primary-kernel value.

Source: native corestriction of the actual original joint quotient map.
-/
theorem jointExactHomologyPrimaryKernelMap_val
    (q : (jointExactHomologyPrimaryProjection F G r S m).ker) :
    (jointExactHomologyPrimaryKernelMap F G r b m q).val =
      jointExactHomologyCokernelMap F G r b m q.val := rfl

/-- **The earned secondary kernel chart is natural for actual original residual quotient maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, the actual primary-kernel
map of its source chart is the target chart of the original residual quotient image.

Source: actual residual inclusion naturality and the earned secondary chart's original values.
-/
theorem jointExactHomologySecondaryKernelEquiv_naturality
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyPrimaryKernelMap F G r b m
        (jointExactHomologySecondaryKernelEquiv F G r S m q) =
      jointExactHomologySecondaryKernelEquiv F G r T m
        (jointExactHomologyResidualMap F G r b m q) := by
  apply Subtype.ext
  exact jointExactHomologyResidualInclusion_naturality F G r b m q

/-- **The earned actual secondary class map is natural for original primary-kernel maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, the secondary class of its
actual primary-kernel image is the original residual quotient map of its source secondary class.

Source: earned secondary kernel-chart naturality and its actual native inverse equations.
-/
theorem jointExactHomologySecondaryClass_naturality
    (q : (jointExactHomologyPrimaryProjection F G r S m).ker) :
    jointExactHomologySecondaryClass F G r T m (jointExactHomologyPrimaryKernelMap F G r b m q) =
      jointExactHomologyResidualMap F G r b m (jointExactHomologySecondaryClass F G r S m q) := by
  apply (jointExactHomologySecondaryKernelEquiv F G r T m).injective
  change jointExactHomologySecondaryKernelEquiv F G r T m
    ((jointExactHomologySecondaryKernelEquiv F G r T m).symm
      (jointExactHomologyPrimaryKernelMap F G r b m q)) =
      jointExactHomologySecondaryKernelEquiv F G r T m (jointExactHomologyResidualMap F G r b m
        ((jointExactHomologySecondaryKernelEquiv F G r S m).symm q))
  rw [LinearEquiv.apply_symm_apply,
    ← jointExactHomologySecondaryKernelEquiv_naturality F G r b m,
    LinearEquiv.apply_symm_apply]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
