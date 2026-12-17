/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedSingleRowActualUnit

/-!
# Coefficient coherence of the original single-row model and native unit

The original bounded chain complex $A$ in $C^{\mathrm{op}}$ gives a bounded
cochain input $K=A^{\mathrm{unop}}$ and the same native single-row total $J$.
With injective terms in $K$, the computed original augmentation $u:K\to J$
is an isomorphism and $J$ has injective terms. For any additive $F,G:C\to D$
and arbitrary $\eta:F\to G$, the actual $\eta_J$ and $R^+\eta$ commute with
the two computed original-model charts and the two original native units.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [EnoughInjectives C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (A : ChainComplex Cᵒᵖ ℤ) (bound : ℤ)
  (hA : ∀ i : ℤ, i < bound → IsZero (A.X i))
  (hI : ∀ i : ℤ, Injective (A.unop.X i))
  (F G : C ⥤ D) [F.Additive] [G.Additive]

local notation "K" => boundedOriginalProductTotalInputPlus bound A hA
local notation "J" => originalSingleRowTotalPlus A bound hA
local notation "u" => originalSingleRowAugmentation A bound hA
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus D ⥤ DerivedCategory.Plus D)
local notation "cF" => originalSingleRowRightDerivedPlusIso A bound hA hI F
local notation "cG" => originalSingleRowRightDerivedPlusIso A bound hA hI G

/-- **The original model coefficient square.** The actual coefficient on
$F(J)$ followed by the computed $G$ chart equals the computed $F$ chart followed
by $R^+\eta$ on the actual derived original input. The augmentation $u$ and all
model hypotheses are earned by the original single-row construction.

Source: derived here. -/
lemma originalSingleRowRightDerivedPlusIso_coefficient (η : F ⟶ G) :
    QD.map (η.mapCochainComplexPlus.app J) ≫ cG.hom =
      cF.hom ≫ η.rightDerivedFunctorPlus.app (QC.obj K) := by
  letI : ∀ i : ℤ, Injective (J.obj.X i) := originalSingleRowTotalPlus_injective A bound hA hI
  exact (F.boundedInjectiveModelDerivedPlusIso_coefficient η u).symm

/-- **The same original single-row augmentation coefficient square.** Native
coefficient naturality on the actual original augmentation gives the same
source map and the same mapped original total map after passing to the derived
category. No compatibility square is a supplied outcome.

Source: derived here. -/
lemma originalSingleRowAugmentation_coefficient (η : F ⟶ G) :
    QD.map (F.mapCochainComplexPlus.map u) ≫ QD.map (η.mapCochainComplexPlus.app J) =
      QD.map (η.mapCochainComplexPlus.app K) ≫ QD.map (G.mapCochainComplexPlus.map u) := by
  rw [← QD.map_comp, ← QD.map_comp, η.mapCochainComplexPlus.naturality u]

/-- **The exact original unit coefficient square.** The two original mapped
augmentations followed by their two computed model charts commute with the
actual native right-derived coefficient map. This is the original single-row
unit, rather than a chosen replacement map.

Source: derived here. -/
lemma originalSingleRowRightDerivedPlusIso_unit_coefficient (η : F ⟶ G) :
    QD.map (F.mapCochainComplexPlus.map u) ≫ cF.hom ≫
        η.rightDerivedFunctorPlus.app (QC.obj K) =
      QD.map (η.mapCochainComplexPlus.app K) ≫
        QD.map (G.mapCochainComplexPlus.map u) ≫ cG.hom := by
  rw [← originalSingleRowRightDerivedPlusIso_coefficient, ← Category.assoc,
    originalSingleRowAugmentation_coefficient, Category.assoc]

/-- **The actual native unit coefficient square.** Replacing each original
augmentation-chart composite by its proved native unit identifies the same
square on the actual original input $K$.

Source: derived here. -/
lemma originalSingleRowNativeUnit_coefficient (η : F ⟶ G) :
    F.rightDerivedFunctorPlusUnit.app K ≫ η.rightDerivedFunctorPlus.app (QC.obj K) =
      QD.map (η.mapCochainComplexPlus.app K) ≫ G.rightDerivedFunctorPlusUnit.app K := by
  rw [← originalSingleRowRightDerivedPlusIso_unit A bound hA hI F,
    ← originalSingleRowRightDerivedPlusIso_unit A bound hA hI G, Category.assoc]
  exact originalSingleRowRightDerivedPlusIso_unit_coefficient A bound hA hI F G η

/-- **The actual coefficient is determined by the original model.** Since
$c_F$ is the computed chart, the native $R^+\eta$ map equals the actual
$\eta_J$ map conjugated by the two computed charts. No coefficient isomorphism
or model comparison is supplied as a hypothesis.

Source: derived here. -/
lemma originalSingleRowRightDerivedCoefficient_eq (η : F ⟶ G) :
    η.rightDerivedFunctorPlus.app (QC.obj K) =
      cF.inv ≫ QD.map (η.mapCochainComplexPlus.app J) ≫ cG.hom := by
  apply (cancel_epi cF.hom).1
  simp only [← Category.assoc, Iso.hom_inv_id_assoc]
  exact (originalSingleRowRightDerivedPlusIso_coefficient A bound hA hI F G η).symm

end HomologicalComplex₂
