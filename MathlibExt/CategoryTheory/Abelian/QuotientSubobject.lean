/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Subobjects above the kernel of an epimorphism

The image and inverse-image functors identify subobjects of the quotient
with source subobjects containing the actual kernel. The image functor
preserves all suprema and preserves infima of kernel-containing families.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (q : X ⟶ Y)

/-- Pulling a subobject back along an epimorphism and then taking its
image recovers that same subobject. -/
theorem exists_pullback_eq_of_epi [Epi q] (Q : Subobject Y) :
    («exists» q).obj ((pullback q).obj Q) = Q := by
  rw [exists_eq_imageSubobject]
  letI : StrongEpi (pullbackπ q Q) := strongEpi_of_epi (pullbackπ q Q)
  have h := mk_eq_imageSubobject_of_mono (pullbackπ q Q) Q.arrow
    (isPullback q Q).w
  simpa only [mk_arrow] using h.symm

/-- A source subobject containing the kernel is recovered from its
image in the quotient. The kernel bound is essential. -/
theorem pullback_exists_eq_of_kernel_le [Epi q] (P : Subobject X)
    (hP : kernelSubobject q ≤ P) :
    (pullback q).obj ((«exists» q).obj P) = P := by
  rw [exists_eq_imageSubobject]
  let V := imageSubobject (P.arrow ≫ q)
  let R := (pullback q).obj V
  let cP := cokernel.π P.arrow
  let kP := (kernelSubobjectIso q).inv ≫ ofLE (kernelSubobject q) P hP
  have hkP : kP ≫ P.arrow = kernel.ι q := by
    simp only [kP, Category.assoc, ofLE_arrow, kernelSubobject_arrow']
  have hk : kernel.ι q ≫ cP = 0 := by
    calc
      kernel.ι q ≫ cP = (kP ≫ P.arrow) ≫ cP :=
        congrArg (fun t => t ≫ cP) hkP.symm
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  let d := Abelian.epiDesc q cP hk
  have hqd : q ≫ d = cP := Abelian.comp_epiDesc q cP hk
  let t := factorThruImageSubobject (P.arrow ≫ q)
  have ht : t ≫ V.arrow = P.arrow ≫ q := imageSubobject_arrow_comp _
  have hV : V.arrow ≫ d = 0 := by
    apply zero_of_epi_comp t
    rw [← Category.assoc, ht, Category.assoc, hqd, cokernel.condition]
  have hR : R.arrow ≫ cP = 0 := by
    calc
      R.arrow ≫ cP = R.arrow ≫ (q ≫ d) :=
        congrArg (fun t => R.arrow ≫ t) hqd.symm
      _ = (R.arrow ≫ q) ≫ d := (Category.assoc _ _ _).symm
      _ = (pullbackπ q V ≫ V.arrow) ≫ d :=
        congrArg (fun t => t ≫ d) (isPullback q V).w.symm
      _ = 0 := by rw [Category.assoc, hV, comp_zero]
  apply le_antisymm
  · let hker := Abelian.monoIsKernelOfCokernel
      (CokernelCofork.ofπ (cokernel.π P.arrow) (cokernel.condition P.arrow))
      (cokernelIsCokernel P.arrow)
    let l := KernelFork.IsLimit.lift' hker R.arrow hR
    exact le_of_comm l.1 l.2
  · simpa only [exists_eq_imageSubobject] using le_pullback_exists q P

/-- The quotient subobject correspondence uses the actual image and
pullback functors, rather than a chosen lattice bijection. -/
def quotientSubobjectOrderIso [Epi q] :
    Subobject Y ≃o Set.Ici (kernelSubobject q) where
  toFun Q := ⟨(pullback q).obj Q, by
    apply le_pullback_of_comm q (0 : (kernelSubobject q : C) ⟶ (Q : C))
    simp only [zero_comp, kernelSubobject_arrow_comp]⟩
  invFun P := («exists» q).obj P.1
  left_inv Q := exists_pullback_eq_of_epi q Q
  right_inv P := Subtype.ext (pullback_exists_eq_of_kernel_le q P.1 P.2)
  map_rel_iff' := by
    intro Q R
    change (pullback q).obj Q ≤ (pullback q).obj R ↔ Q ≤ R
    constructor
    · intro h
      have h' := (existsPullbackAdj q).gc.monotone_l h
      simpa only [exists_pullback_eq_of_epi] using h'
    · intro h
      exact (existsPullbackAdj q).gc.monotone_u h

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- Image preserves arbitrary infima for a family of subobjects all
containing the kernel of the quotient map. -/
theorem exists_iInf_of_kernel_le [Epi q] {ι : Sort w} (P : ι → Subobject X)
    (hP : ∀ i, kernelSubobject q ≤ P i) :
    («exists» q).obj (⨅ i, P i) = ⨅ i, («exists» q).obj (P i) := by
  apply le_antisymm
  · exact le_iInf (fun i => (existsPullbackAdj q).gc.monotone_l (iInf_le P i))
  · have h : (pullback q).obj (⨅ i, («exists» q).obj (P i)) ≤ ⨅ i, P i := by
      apply le_iInf
      intro i
      have h' := (existsPullbackAdj q).gc.monotone_u
        (iInf_le (fun i => («exists» q).obj (P i)) i)
      simpa only [pullback_exists_eq_of_kernel_le q (P i) (hP i)] using h'
    have h' := (existsPullbackAdj q).gc.monotone_l h
    simpa only [exists_pullback_eq_of_epi] using h'

/-- Image preserves arbitrary suprema by its native adjunction. -/
theorem exists_iSup {ι : Sort w} (P : ι → Subobject X) :
    («exists» q).obj (⨆ i, P i) = ⨆ i, («exists» q).obj (P i) := by
  apply le_antisymm
  · apply ((existsPullbackAdj q).gc _ _).2
    apply iSup_le
    intro i
    exact ((existsPullbackAdj q).gc _ _).1
      (le_iSup (fun i => («exists» q).obj (P i)) i)
  · exact iSup_le (fun i => (existsPullbackAdj q).gc.monotone_l (le_iSup P i))

end CategoryTheory.Subobject


namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (q : X ⟶ Y)

/-- The actual restriction of a morphism to the image of a subobject. -/
def quotientRestriction (U : Subobject X) :
    (U : C) ⟶ ((«exists» q).obj U : C) :=
  (imageFactorisation q U).F.e

/-- The restriction is the image factor, so it is epic. -/
instance quotientRestriction_epi (U : Subobject X) : Epi (quotientRestriction q U) := by
  change Epi (factorThruImage (U.arrow ≫ q) ≫ (existsIsoImage q U).inv)
  infer_instance

/-- The actual image factor commutes with the ambient arrows. -/
@[reassoc]
theorem quotientRestriction_arrow (U : Subobject X) :
    quotientRestriction q U ≫ ((«exists» q).obj U).arrow = U.arrow ≫ q :=
  (imageFactorisation q U).F.fac

variable {B Z : Subobject X}

/-- The inclusion between the two images uses monotonicity of the native image functor. -/
def quotientInclusion (hBZ : B ≤ Z) :
    ((«exists» q).obj B : C) ⟶ ((«exists» q).obj Z : C) :=
  ofLE _ _ ((existsPullbackAdj q).gc.monotone_l hBZ)

/-- The original inclusion and the two actual quotient restrictions form a square. -/
@[reassoc]
theorem quotientInclusion_square (hBZ : B ≤ Z) :
    ofLE B Z hBZ ≫ quotientRestriction q Z =
      quotientRestriction q B ≫ quotientInclusion q hBZ := by
  apply (cancel_mono ((«exists» q).obj Z).arrow).1
  calc
    (ofLE B Z hBZ ≫ quotientRestriction q Z) ≫ ((«exists» q).obj Z).arrow =
        ofLE B Z hBZ ≫ (Z.arrow ≫ q) := by
          rw [Category.assoc, quotientRestriction_arrow]
    _ = B.arrow ≫ q := by rw [← Category.assoc, ofLE_arrow]
    _ = (quotientRestriction q B ≫ quotientInclusion q hBZ) ≫
        ((«exists» q).obj Z).arrow := by
          rw [Category.assoc]
          change B.arrow ≫ q = quotientRestriction q B ≫
            (ofLE _ _ ((existsPullbackAdj q).gc.monotone_l hBZ) ≫
              ((«exists» q).obj Z).arrow)
          rw [ofLE_arrow, quotientRestriction_arrow]

/-- The kernel of the restriction to Z factors through any B below Z
which contains the kernel of the original quotient. -/
def quotientRestrictionKernelToLower (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) : kernel (quotientRestriction q Z) ⟶ (B : C) :=
  kernel.lift q (kernel.ι (quotientRestriction q Z) ≫ Z.arrow) (by
      rw [Category.assoc, ← quotientRestriction_arrow q Z, ← Category.assoc,
        kernel.condition, zero_comp]) ≫
    (kernelSubobjectIso q).inv ≫ ofLE (kernelSubobject q) B hK

/-- This is a factorization of the actual kernel inclusion, not a chosen kernel comparison. -/
@[reassoc]
theorem quotientRestrictionKernelToLower_fac (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) :
    quotientRestrictionKernelToLower q hBZ hK ≫ ofLE B Z hBZ =
      kernel.ι (quotientRestriction q Z) := by
  apply (cancel_mono Z.arrow).1
  simp only [quotientRestrictionKernelToLower, Category.assoc, ofLE_arrow,
    kernelSubobject_arrow', kernel.lift_ι]

/-- A morphism out of Z killing B kills the kernel of its quotient restriction. -/
theorem quotientRestriction_kernel_comp_zero (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) {W : C} (m : (Z : C) ⟶ W)
    (hm : ofLE B Z hBZ ≫ m = 0) :
    kernel.ι (quotientRestriction q Z) ≫ m = 0 := by
  rw [← quotientRestrictionKernelToLower_fac q hBZ hK, Category.assoc, hm, comp_zero]

/-- The actual quotient of Z carries the descended map after the kernel has been killed. -/
def quotientDescToUpper (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B)
    {W : C} (m : (Z : C) ⟶ W) (hm : ofLE B Z hBZ ≫ m = 0) :
    ((«exists» q).obj Z : C) ⟶ W :=
  Abelian.epiDesc (quotientRestriction q Z) m
    (quotientRestriction_kernel_comp_zero q hBZ hK m hm)

@[reassoc]
theorem quotientRestriction_comp_descToUpper (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) {W : C} (m : (Z : C) ⟶ W)
    (hm : ofLE B Z hBZ ≫ m = 0) :
    quotientRestriction q Z ≫ quotientDescToUpper q hBZ hK m hm = m :=
  Abelian.comp_epiDesc _ _ _

/-- The descended map kills the image of B, by cancellation of its epic restriction. -/
theorem quotientInclusion_comp_descToUpper_zero (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) {W : C} (m : (Z : C) ⟶ W)
    (hm : ofLE B Z hBZ ≫ m = 0) :
    quotientInclusion q hBZ ≫ quotientDescToUpper q hBZ hK m hm = 0 := by
  apply zero_of_epi_comp (quotientRestriction q B)
  rw [← Category.assoc, ← quotientInclusion_square q hBZ, Category.assoc,
    quotientRestriction_comp_descToUpper, hm]

/-- The quotient descent is constructed by the two actual cokernel universal properties. -/
def quotientCokernelDesc (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B)
    {W : C} (m : (Z : C) ⟶ W) (hm : ofLE B Z hBZ ≫ m = 0) :
    cokernel (quotientInclusion q hBZ) ⟶ W :=
  cokernel.desc (quotientInclusion q hBZ) (quotientDescToUpper q hBZ hK m hm)
    (quotientInclusion_comp_descToUpper_zero q hBZ hK m hm)

@[reassoc]
theorem quotientRestriction_π_comp_cokernelDesc (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) {W : C} (m : (Z : C) ⟶ W)
    (hm : ofLE B Z hBZ ≫ m = 0) :
    (quotientRestriction q Z ≫ cokernel.π (quotientInclusion q hBZ)) ≫
        quotientCokernelDesc q hBZ hK m hm = m := by
  rw [Category.assoc]
  dsimp only [quotientCokernelDesc]
  rw [cokernel.π_desc, quotientRestriction_comp_descToUpper]

/-- The composite of the quotient restriction and the new cokernel kills B. -/
theorem quotientInclusion_comp_π_zero (hBZ : B ≤ Z) :
    ofLE B Z hBZ ≫
      (quotientRestriction q Z ≫ cokernel.π (quotientInclusion q hBZ)) = 0 := by
  rw [← Category.assoc, quotientInclusion_square q hBZ, Category.assoc,
    cokernel.condition, comp_zero]

/-- The new cokernel, viewed through the actual restriction, is a cokernel of the old inclusion. -/
def quotientCokernelIsCokernel (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    IsColimit (CokernelCofork.ofπ
      (quotientRestriction q Z ≫ cokernel.π (quotientInclusion q hBZ))
      (quotientInclusion_comp_π_zero q hBZ)) :=
  CokernelCofork.IsColimit.ofπ' _ _ (fun m hm =>
    ⟨quotientCokernelDesc q hBZ hK m hm,
      quotientRestriction_π_comp_cokernelDesc q hBZ hK m hm⟩)

/-- Quotienting both B and Z by the same kernel preserves Z/B.
The isomorphism is earned from the constructed cokernel universal property. -/
def quotientCokernelIso (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    cokernel (ofLE B Z hBZ) ≅ cokernel (quotientInclusion q hBZ) :=
  (cokernelIsCokernel (ofLE B Z hBZ)).coconePointUniqueUpToIso
    (quotientCokernelIsCokernel q hBZ hK)

/-- The isomorphism has the actual quotient restriction as its projection factor. -/
@[reassoc]
theorem π_comp_quotientCokernelIso_hom (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) :
    cokernel.π (ofLE B Z hBZ) ≫ (quotientCokernelIso q hBZ hK).hom =
      quotientRestriction q Z ≫ cokernel.π (quotientInclusion q hBZ) :=
  (cokernelIsCokernel (ofLE B Z hBZ)).comp_coconePointUniqueUpToIso_hom
    (quotientCokernelIsCokernel q hBZ hK) WalkingParallelPair.one

@[reassoc]
theorem quotientRestriction_π_comp_quotientCokernelIso_inv (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) :
    (quotientRestriction q Z ≫ cokernel.π (quotientInclusion q hBZ)) ≫
        (quotientCokernelIso q hBZ hK).inv = cokernel.π (ofLE B Z hBZ) :=
  (cokernelIsCokernel (ofLE B Z hBZ)).comp_coconePointUniqueUpToIso_inv
    (quotientCokernelIsCokernel q hBZ hK) WalkingParallelPair.one

/-- The earned isomorphism is the actual map of cokernels of the inclusion square. -/
theorem quotientCokernelIso_hom_eq_map (hBZ : B ≤ Z)
    (hK : kernelSubobject q ≤ B) :
    (quotientCokernelIso q hBZ hK).hom =
      cokernel.map (ofLE B Z hBZ) (quotientInclusion q hBZ)
        (quotientRestriction q B) (quotientRestriction q Z)
        (quotientInclusion_square q hBZ) := by
  apply (cancel_epi (cokernel.π (ofLE B Z hBZ))).1
  rw [π_comp_quotientCokernelIso_hom]
  exact (cokernel.π_desc _ _ _).symm

/-- The actual map of cokernels is invertible because of the universal property above. -/
theorem isIso_quotientCokernelMap (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    IsIso (cokernel.map (ofLE B Z hBZ) (quotientInclusion q hBZ)
      (quotientRestriction q B) (quotientRestriction q Z)
      (quotientInclusion_square q hBZ)) := by
  rw [← quotientCokernelIso_hom_eq_map q hBZ hK]
  infer_instance

end CategoryTheory.Subobject


namespace CategoryTheory.Subobject

universe w'
variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
variable {X Y : C} (q : X ⟶ Y) [Epi q]
variable {ι : Sort w} {κ : Sort w'}
variable (Zs : ι → Subobject X) (Bs : κ → Subobject X)

/-- Every boundary is below every cycle, hence their supremum is below the cycle infimum. -/
theorem familyBoundary_le_cycle (hBZ : ∀ j i, Bs j ≤ Zs i) :
    (⨆ j, Bs j) ≤ ⨅ i, Zs i :=
  iSup_le (fun j => le_iInf (fun i => hBZ j i))

/-- The same order relation holds for their actual images. -/
theorem familyImageBoundary_le_cycle (hBZ : ∀ j i, Bs j ≤ Zs i) :
    (⨆ j, («exists» q).obj (Bs j)) ≤ ⨅ i, («exists» q).obj (Zs i) :=
  iSup_le (fun j => le_iInf (fun i => (existsPullbackAdj q).gc.monotone_l (hBZ j i)))

/-- The cycle-family equality gives an isomorphism of the actual chosen underlying objects. -/
def familyCycleImageIso (hZ : ∀ i, kernelSubobject q ≤ Zs i) :
    ((«exists» q).obj (⨅ i, Zs i) : C) ≅ ((⨅ i, («exists» q).obj (Zs i) : Subobject Y) : C) :=
  eqToIso (congrArg (fun U : Subobject Y => (U : C)) (exists_iInf_of_kernel_le q Zs hZ))

/-- Image preserves the boundary supremum without a bound on each individual boundary. -/
def familyBoundaryImageIso :
    ((«exists» q).obj (⨆ j, Bs j) : C) ≅ ((⨆ j, («exists» q).obj (Bs j) : Subobject Y) : C) :=
  eqToIso (congrArg (fun U : Subobject Y => (U : C)) (exists_iSup q Bs))

@[reassoc]
theorem familyCycleImageIso_arrow (hZ : ∀ i, kernelSubobject q ≤ Zs i) :
    (familyCycleImageIso q Zs hZ).hom ≫ (⨅ i, («exists» q).obj (Zs i)).arrow =
      ((«exists» q).obj (⨅ i, Zs i)).arrow := by
  exact arrow_congr _ _ (exists_iInf_of_kernel_le q Zs hZ)

@[reassoc]
theorem familyBoundaryImageIso_arrow :
    (familyBoundaryImageIso q Bs).hom ≫ (⨆ j, («exists» q).obj (Bs j)).arrow =
      ((«exists» q).obj (⨆ j, Bs j)).arrow := by
  exact arrow_congr _ _ (exists_iSup q Bs)

/-- The cycle restriction retains the actual ambient quotient equation. -/
def familyCycleRestriction (hZ : ∀ i, kernelSubobject q ≤ Zs i) :
    ((⨅ i, Zs i : Subobject X) : C) ⟶
      ((⨅ i, («exists» q).obj (Zs i) : Subobject Y) : C) :=
  quotientRestriction q (⨅ i, Zs i) ≫ (familyCycleImageIso q Zs hZ).hom

/-- The boundary restriction is constructed even if only the total boundary contains the kernel. -/
def familyBoundaryRestriction :
    ((⨆ j, Bs j : Subobject X) : C) ⟶
      ((⨆ j, («exists» q).obj (Bs j) : Subobject Y) : C) :=
  quotientRestriction q (⨆ j, Bs j) ≫ (familyBoundaryImageIso q Bs).hom

@[reassoc]
theorem familyCycleRestriction_arrow (hZ : ∀ i, kernelSubobject q ≤ Zs i) :
    familyCycleRestriction q Zs hZ ≫ (⨅ i, («exists» q).obj (Zs i)).arrow =
      (⨅ i, Zs i).arrow ≫ q := by
  rw [familyCycleRestriction, Category.assoc, familyCycleImageIso_arrow,
    quotientRestriction_arrow]

@[reassoc]
theorem familyBoundaryRestriction_arrow :
    familyBoundaryRestriction q Bs ≫ (⨆ j, («exists» q).obj (Bs j)).arrow =
      (⨆ j, Bs j).arrow ≫ q := by
  rw [familyBoundaryRestriction, Category.assoc, familyBoundaryImageIso_arrow,
    quotientRestriction_arrow]

/-- The underlying-object equalities carry the inclusion of total boundaries to total cycles. -/
theorem familyImageInclusion_square (hZ : ∀ i, kernelSubobject q ≤ Zs i)
    (hBZ : ∀ j i, Bs j ≤ Zs i) :
    quotientInclusion q (familyBoundary_le_cycle Zs Bs hBZ) ≫
        (familyCycleImageIso q Zs hZ).hom =
      (familyBoundaryImageIso q Bs).hom ≫
        ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ) := by
  apply (cancel_mono (⨅ i, («exists» q).obj (Zs i)).arrow).1
  simp only [quotientInclusion, Category.assoc, familyCycleImageIso_arrow,
    familyBoundaryImageIso_arrow, ofLE_arrow]

/-- The two family restrictions form the actual quotient square. -/
theorem familyQuotient_square (hZ : ∀ i, kernelSubobject q ≤ Zs i)
    (hBZ : ∀ j i, Bs j ≤ Zs i) :
    ofLE _ _ (familyBoundary_le_cycle Zs Bs hBZ) ≫ familyCycleRestriction q Zs hZ =
      familyBoundaryRestriction q Bs ≫
        ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ) := by
  rw [familyCycleRestriction, ← Category.assoc, quotientInclusion_square,
    Category.assoc, familyImageInclusion_square q Zs Bs hZ hBZ, ← Category.assoc]
  rfl

/-- The arbitrary-family quotient comparison is earned from the previously constructed
cokernel universal property and the actual underlying-object transports. -/
def familyQuotientIso (hZ : ∀ i, kernelSubobject q ≤ Zs i)
    (hBZ : ∀ j i, Bs j ≤ Zs i) (hK : kernelSubobject q ≤ ⨆ j, Bs j) :
    cokernel (ofLE _ _ (familyBoundary_le_cycle Zs Bs hBZ)) ≅
      cokernel (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ)) :=
  quotientCokernelIso q (familyBoundary_le_cycle Zs Bs hBZ) hK ≪≫
    cokernel.mapIso (quotientInclusion q (familyBoundary_le_cycle Zs Bs hBZ))
      (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ))
      (familyBoundaryImageIso q Bs) (familyCycleImageIso q Zs hZ)
      (familyImageInclusion_square q Zs Bs hZ hBZ)

/-- The comparison has the actual cycle restriction as its projection factor. -/
@[reassoc]
theorem π_comp_familyQuotientIso_hom (hZ : ∀ i, kernelSubobject q ≤ Zs i)
    (hBZ : ∀ j i, Bs j ≤ Zs i) (hK : kernelSubobject q ≤ ⨆ j, Bs j) :
    cokernel.π (ofLE _ _ (familyBoundary_le_cycle Zs Bs hBZ)) ≫
        (familyQuotientIso q Zs Bs hZ hBZ hK).hom =
      familyCycleRestriction q Zs hZ ≫
        cokernel.π (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ)) := by
  let h := familyBoundary_le_cycle Zs Bs hBZ
  let e := cokernel.mapIso (quotientInclusion q h)
    (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ))
    (familyBoundaryImageIso q Bs) (familyCycleImageIso q Zs hZ)
    (familyImageInclusion_square q Zs Bs hZ hBZ)
  have he : cokernel.π (quotientInclusion q h) ≫ e.hom =
      (familyCycleImageIso q Zs hZ).hom ≫
        cokernel.π (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ)) :=
    cokernel.π_desc _ _ _
  change cokernel.π (ofLE _ _ h) ≫ (quotientCokernelIso q h hK ≪≫ e).hom = _
  rw [Iso.trans_hom, ← Category.assoc, π_comp_quotientCokernelIso_hom,
    Category.assoc, he]
  simp only [familyCycleRestriction, Category.assoc]

/-- The actual family comparison is the map of cokernels of its restriction square. -/
theorem familyQuotientIso_hom_eq_map (hZ : ∀ i, kernelSubobject q ≤ Zs i)
    (hBZ : ∀ j i, Bs j ≤ Zs i) (hK : kernelSubobject q ≤ ⨆ j, Bs j) :
    (familyQuotientIso q Zs Bs hZ hBZ hK).hom =
      cokernel.map (ofLE _ _ (familyBoundary_le_cycle Zs Bs hBZ))
        (ofLE _ _ (familyImageBoundary_le_cycle q Zs Bs hBZ))
        (familyBoundaryRestriction q Bs) (familyCycleRestriction q Zs hZ)
        (familyQuotient_square q Zs Bs hZ hBZ) := by
  apply (cancel_epi (cokernel.π (ofLE _ _ (familyBoundary_le_cycle Zs Bs hBZ)))).1
  rw [π_comp_familyQuotientIso_hom]
  exact (cokernel.π_desc _ _ _).symm

/-- Naturality of composable quotient squares is the native cokernel functor's map law.
No new functoriality engine is required. -/
example {f g h : Arrow C} (u : f ⟶ g) (v : g ⟶ h) :
    (coker (C := C)).map (u ≫ v) = (coker (C := C)).map u ≫ (coker (C := C)).map v :=
  Functor.map_comp _ _ _

end CategoryTheory.Subobject
