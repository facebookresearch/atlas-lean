/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProduct
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupOneOne

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductCochainLowDegree
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupOneTwo
public import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.LowDegreeThreeFunctoriality

/-!
# Low-degree specializations of the graded cup product

For representations A and B of a group G over a commutative ring k, the general pairing
H¹(G,A) ⊗ H¹(G,B) → H²(G,A ⊗ B) agrees with the bilinear low-degree cup product.
The degree-(1,2) pairing also agrees with `cupOneTwo`, induced by the cocycle
`(g,h,j) ↦ x(g) ⊗ g·y(h,j)`. On one-cocycle representatives x and y, both degree-(1,1)
products give the class of
(g,h) ↦ x(g) ⊗ g·y(h). The comparison uses the native cycle inclusions and homology projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The general degree-(1,1) cup on represented classes is the explicit binary cocycle class. -/
theorem cup_one_one_H1π (A B : Rep k G) (x : cocycles₁ A) (y : cocycles₁ B) :
    (cup G k A B 1 1).hom (H1π A x ⊗ₜ[k] H1π B y) =
      H2π (A ⊗ B) (cupCocycleOneOne A B x y) := by
  let zA : (inhomogeneousCochains A).cycles 1 := (isoCocycles₁ A).inv x
  let zB : (inhomogeneousCochains B).cycles 1 := (isoCocycles₁ B).inv y
  let zAB : (inhomogeneousCochains (A ⊗ B)).cycles 2 :=
    (isoCocycles₂ (A ⊗ B)).inv (cupCocycleOneOne A B x y)
  have hcycles :
      ((inhomogeneousCupPairing G k A B).pairCycles 1 1).hom (zA ⊗ₜ[k] zB) = zAB := by
    apply (ModuleCat.mono_iff_injective
      ((inhomogeneousCochains (A ⊗ B)).iCycles 2)).1 inferInstance
    refine (HomologicalComplex.CochainGradedPairing.pairCycles_i_apply k
      (inhomogeneousCupPairing G k A B) 1 1 zA zB).trans ?_
    dsimp only [zA, zB, zAB]
    have hx := isoCocycles₁_inv_comp_iCocycles_apply A x
    have hy := isoCocycles₁_inv_comp_iCocycles_apply B y
    have hz := isoCocycles₂_inv_comp_iCocycles_apply (A ⊗ B) (cupCocycleOneOne A B x y)
    erw [hx, hy, hz]
    funext g
    erw [inhomogeneousCupPairing_apply]
    simp [cochainsIso₁, cochainsIso₂, Fin.partialProd]
    rfl
  have hpair := HomologicalComplex.CochainGradedPairing.pairHomology_π_apply k
    (inhomogeneousCupPairing G k A B) 1 1 zA zB
  calc
    _ = ((inhomogeneousCochains (A ⊗ B)).homologyπ 2).hom
        (((inhomogeneousCupPairing G k A B).pairCycles 1 1).hom (zA ⊗ₜ[k] zB)) := by
      simpa only [cup, H1π, ModuleCat.hom_comp, LinearMap.comp_apply, zA, zB] using hpair
    _ = ((inhomogeneousCochains (A ⊗ B)).homologyπ 2).hom zAB :=
      congrArg ((inhomogeneousCochains (A ⊗ B)).homologyπ 2).hom hcycles
    _ = H2π (A ⊗ B) (cupCocycleOneOne A B x y) := rfl

/-- The general degree-(1,1) cup agrees with the bilinear low-degree cup on all classes. -/
theorem cup_one_one_eq_cupOneOne (A B : Rep k G) (a : H1 A) (b : H1 B) :
    (cup G k A B 1 1).hom (a ⊗ₜ[k] b) = cupOneOne A B a b := by
  induction a using H1_induction_on with
  | h x =>
    induction b using H1_induction_on with
    | h y => rw [cup_one_one_H1π, cupOneOne_H1π_H1π]

/-- As linear maps, the general degree-(1,1) cup is the tensor lift of the low-degree cup. -/
theorem cup_one_one_eq_tensorLift (A B : Rep k G) :
    (cup G k A B 1 1).hom = TensorProduct.lift (cupOneOne A B) := by
  apply TensorProduct.ext'
  intro a b
  simpa only [TensorProduct.lift.tmul] using cup_one_one_eq_cupOneOne A B a b

private theorem pairCycles_one_two
    (G : Type u) [Group G] (k : Type u) [CommRing k] (A B : Rep k G) (x : cocycles₁ A) (y : cocycles₂ B) :
    ((inhomogeneousCupPairing G k A B).pairCycles 1 2).hom
        ((isoCocycles₁ A).inv x ⊗ₜ[k] (isoCocycles₂ B).inv y) =
      (isoCocycles₃ (A ⊗ B)).inv (cupCocycleOneTwo A B x y) := by
  apply (ModuleCat.mono_iff_injective (iCocycles (A ⊗ B) 3)).1 inferInstance
  change ((inhomogeneousCochains (A ⊗ B)).iCycles 3).hom
      (((inhomogeneousCupPairing G k A B).pairCycles 1 2).hom
        ((isoCocycles₁ A).inv.hom x ⊗ₜ[k] (isoCocycles₂ B).inv.hom y)) =
    ((inhomogeneousCochains (A ⊗ B)).iCycles 3).hom
      ((isoCocycles₃ (A ⊗ B)).inv.hom (cupCocycleOneTwo A B x y))
  rw [HomologicalComplex.CochainGradedPairing.pairCycles_i_apply k
    (inhomogeneousCupPairing G k A B) 1 2]
  have hx := isoCocycles₁_inv_comp_iCocycles_apply A x
  have hy := isoCocycles₂_inv_comp_iCocycles_apply B y
  have hz := isoCocycles₃_inv_comp_iCocycles_apply (A ⊗ B)
    (cupCocycleOneTwo A B x y)
  change (iCocycles A 1).hom ((isoCocycles₁ A).inv x) = (cochainsIso₁ A).inv x at hx
  change (iCocycles B 2).hom ((isoCocycles₂ B).inv y) = (cochainsIso₂ B).inv y at hy
  change (iCocycles (A ⊗ B) 3).hom
      ((isoCocycles₃ (A ⊗ B)).inv (cupCocycleOneTwo A B x y)) =
    (cochainsIso₃ (A ⊗ B)).inv (cupCochainOneTwo A B x y) at hz
  rw [hx, hy, hz]
  apply (ModuleCat.mono_iff_injective (cochainsIso₃ (A ⊗ B)).hom).1 inferInstance
  simpa using inhomogeneousCupPairing_one_two G k A B x y

/-- Let `A,B` be representations of a group `G` over a commutative ring `k`, `x ∈ H¹(G,A)`, and `y
∈ H²(G,B)`. Then `(cup G k A B 1 2)(x ⊗ₜ[k] y) = cupOneTwo A B x y` in `H³(G,A ⊗ B)`. -/
theorem cup_one_two_apply
    (G : Type u) [Group G] (k : Type u) [CommRing k] (A B : Rep k G) (x : H1 A) (y : H2 B) :
    (cup G k A B 1 2).hom (x ⊗ₜ[k] y) = cupOneTwo A B x y := by
  induction x using H1_induction_on with
  | _ x =>
    induction y using H2_induction_on with
    | _ y =>
      rw [cupOneTwo_H1π_H2π]
      change ((inhomogeneousCupPairing G k A B).pairHomology 1 2).hom
          (((inhomogeneousCochains A).homologyπ 1).hom ((isoCocycles₁ A).inv.hom x) ⊗ₜ[k]
            ((inhomogeneousCochains B).homologyπ 2).hom ((isoCocycles₂ B).inv.hom y)) =
        ((inhomogeneousCochains (A ⊗ B)).homologyπ 3).hom
          ((isoCocycles₃ (A ⊗ B)).inv.hom (cupCocycleOneTwo A B x y))
      rw [HomologicalComplex.CochainGradedPairing.pairHomology_π_apply k
        (inhomogeneousCupPairing G k A B) 1 2,
        pairCycles_one_two]

/-- For representations `A,B` of a group `G` over a commutative ring `k`, `cup G k A B 1 2 =
ModuleCat.ofHom (TensorProduct.lift (cupOneTwo A B))` as maps `H¹(G,A) ⊗ₖ H²(G,B) → H³(G,A ⊗
B)`. -/
theorem cup_one_two
    (G : Type u) [Group G] (k : Type u) [CommRing k] (A B : Rep k G) :
    cup G k A B 1 2 = ModuleCat.ofHom (TensorProduct.lift (cupOneTwo A B)) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  rw [cup_one_two_apply]
  rfl

end groupCohomology
