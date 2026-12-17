/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso

/-!
# Exact target comparison through an actual bounded injective model

Let $u:K\to J$ be an actual quasi-isomorphism of bounded below complexes,
where every original term $J^i$ is injective. Let $F:C\to D$ be additive
and let additive $E:D\to A$ preserve homology. The existing given-model
charts compute $H^n(R^+(EF)(K))$ and $H^n(R^+F(K))$ from the same original
$J$. The canonical homology comparison for $E$ therefore gives an isomorphism
between the first object and $E$ of the second.

The comparison below preserves the actual ordinary complex-level derived
units. It uses the original augmentation $u$ and does not assume a target
comparison isomorphism or an expected compatibility square.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC wC uD vD wD uA vA wA

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable (F : C ⥤ D) [F.Additive] (E : D ⥤ A) [E.Additive] [E.PreservesHomology]

local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "HD" => DerivedCategory.Plus.homologyFunctor D
local notation "HA" => DerivedCategory.Plus.homologyFunctor A

/-- **The exact target chart on the original mapped model.** For the actual
bounded complex $J$, the canonical comparison identifies $H^n(EFJ)$ with
$E(H^n(FJ))$.

Source: derived here.
-/
def boundedModelExactTargetHomologyIso (J : CochainComplex.Plus C) (n : ℤ) :
    (((F ⋙ E).mapHomologicalComplex (.up ℤ)).obj J.obj).homology n ≅
      E.obj (((F.mapHomologicalComplex (.up ℤ)).obj J.obj).homology n) :=
  (E.mapHomologicalComplexHomologyIso (.up ℤ) n).app
    ((F.mapHomologicalComplex (.up ℤ)).obj J.obj)

/-- **The actual derived exact-target chart.** For a quasi-isomorphism
$u:K\to J$ with termwise injective $J$, compose the two existing given-model
charts with canonical homology preservation by $E$.

Source: derived here.
-/
def boundedModelDerivedExactTargetIso {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    (HA n).obj ((F ⋙ E).rightDerivedFunctorPlus.obj (QC.obj K)) ≅
      E.obj ((HD n).obj (F.rightDerivedFunctorPlus.obj (QC.obj K))) :=
  (boundedInjectiveModelRightDerivedPlusCohomologyIso (F ⋙ E) u n).symm ≪≫
    boundedModelExactTargetHomologyIso F E J n ≪≫
    E.mapIso (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n)

/-- **Original chart readout.** Starting with $H^n(EFJ)$ and using its
existing derived-model chart followed by the new target chart equals the
canonical homology comparison followed by $E$ of the original $F$ chart.

Source: derived here.
-/
@[reassoc]
lemma boundedModelDerivedExactTargetIso_model {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    (boundedInjectiveModelRightDerivedPlusCohomologyIso (F ⋙ E) u n).hom ≫
        (boundedModelDerivedExactTargetIso F E u n).hom =
      (boundedModelExactTargetHomologyIso F E J n).hom ≫
        E.map (boundedInjectiveModelRightDerivedPlusCohomologyIso F u n).hom := by
  simp [boundedModelDerivedExactTargetIso]

/-- **Canonical exact-target square for the original augmentation.** The
homology map of $EFu$ followed by the target chart on $J$ equals the chart
on $K$ followed by $E$ of the actual homology map of $Fu$.

Source: derived here.
-/
@[reassoc]
lemma boundedModelExactTargetHomologyIso_augmentation {K J : CochainComplex.Plus C}
    (u : K ⟶ J) (n : ℤ) :
    homologyMap (((F ⋙ E).mapHomologicalComplex (.up ℤ)).map u.hom) n ≫
        (boundedModelExactTargetHomologyIso F E J n).hom =
      (boundedModelExactTargetHomologyIso F E K n).hom ≫
        E.map (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u.hom) n) :=
  E.mapHomologicalComplexHomologyIso_hom_naturality (.up ℤ) n
    ((F.mapHomologicalComplex (.up ℤ)).map u.hom)

/-- **Naturality of the actual ordinary cohomology unit.** The canonical
bounded below derived unit intertwines the original cochain map $f:K\to L$
with its canonical derived image, after the original cochain-to-derived
homology comparison. No model or expected unit square is assumed.

Source: derived here.
-/
@[reassoc]
lemma actualRightDerivedPlusCohomologyUnit_naturality {K L : CochainComplex.Plus C}
    (f : K ⟶ L) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f.hom) n ≫
        rightDerivedPlusCohomologyUnit F L n =
      rightDerivedPlusCohomologyUnit F K n ≫
        (HD n).map (F.rightDerivedFunctorPlus.map (QC.map f)) := by
  let KD := (F.mapHomologicalComplex (.up ℤ)).obj K.obj
  let LD := (F.mapHomologicalComplex (.up ℤ)).obj L.obj
  let φ : KD ⟶ LD := (F.mapHomologicalComplex (.up ℤ)).map f.hom
  have ht : homologyMap φ n ≫ (DerivedCategory.homologyFunctorFactors D n).inv.app LD =
      (DerivedCategory.homologyFunctorFactors D n).inv.app KD ≫
        (HD n).map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f)) :=
    (DerivedCategory.homologyFunctorFactors D n).inv.naturality φ
  change homologyMap φ n ≫
      ((DerivedCategory.homologyFunctorFactors D n).inv.app LD ≫
        (HD n).map (F.rightDerivedFunctorPlusUnit.app L)) =
    ((DerivedCategory.homologyFunctorFactors D n).inv.app KD ≫
      (HD n).map (F.rightDerivedFunctorPlusUnit.app K)) ≫ _
  rw [← Category.assoc, ht, Category.assoc, ← (HD n).map_comp,
    F.rightDerivedFunctorPlusUnit.naturality f, (HD n).map_comp, ← Category.assoc]

/-- **The actual derived-unit square.** For the same actual $u:K\to J$,
the canonical cohomology unit for $EF$ followed by the derived target chart is
the canonical target chart on $K$ followed by $E$ of the canonical cohomology
unit for $F$. Both units are the actual complex-level derived units.

Source: derived here.
-/
@[reassoc]
lemma boundedModelDerivedExactTargetIso_unit {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    rightDerivedPlusCohomologyUnit (F ⋙ E) K n ≫
        (boundedModelDerivedExactTargetIso F E u n).hom =
      (boundedModelExactTargetHomologyIso F E K n).hom ≫
        E.map (rightDerivedPlusCohomologyUnit F K n) := by
  rw [← boundedInjectiveModelRightDerivedPlusCohomologyIso_unit (F ⋙ E) u n,
    Category.assoc, boundedModelDerivedExactTargetIso_model,
    ← Category.assoc, boundedModelExactTargetHomologyIso_augmentation, Category.assoc,
    ← E.map_comp, boundedInjectiveModelRightDerivedPlusCohomologyIso_unit F u n]

/-- **Original complex-map naturality.** Suppose actual augmentations
$u:K\to J$ and $u':K'\to J'$ form a commuting square with $f:K\to K'$ and
$g:J\to J'$. The computed derived target charts preserve that actual square.
The square is an equality of given augmentation maps, not an expected chart.

Source: derived here.
-/
@[reassoc]
lemma boundedModelDerivedExactTargetIso_naturality
    {K K' J J' : CochainComplex.Plus C} (u : K ⟶ J) (u' : K' ⟶ J')
    [QuasiIso u.hom] [QuasiIso u'.hom]
    [∀ n : ℤ, Injective (J.obj.X n)] [∀ n : ℤ, Injective (J'.obj.X n)]
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') (n : ℤ) :
    (HA n).map ((F ⋙ E).rightDerivedFunctorPlus.map (QC.map f)) ≫
        (boundedModelDerivedExactTargetIso F E u' n).hom =
      (boundedModelDerivedExactTargetIso F E u n).hom ≫
        E.map ((HD n).map (F.rightDerivedFunctorPlus.map (QC.map f))) := by
  apply (cancel_epi (boundedInjectiveModelRightDerivedPlusCohomologyIso (F ⋙ E) u n).hom).1
  rw [← Category.assoc,
    ← boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality (F ⋙ E) u u' f g h n,
    Category.assoc, boundedModelDerivedExactTargetIso_model]
  rw [← Category.assoc, boundedModelExactTargetHomologyIso_augmentation F E g n,
    Category.assoc, ← E.map_comp,
    boundedInjectiveModelRightDerivedPlusCohomologyIso_naturality F u u' f g h n,
    E.map_comp, ← Category.assoc, boundedModelDerivedExactTargetIso_model]

/-- **Coefficient naturality of the original derived target chart.** For
$\alpha:F\to G$ on the same actual $u:K\to J$, the new chart retains both
canonical right-derived coefficient maps and the canonical homology coefficient
map on $J$.

Source: derived here.
-/
@[reassoc]
lemma boundedModelDerivedExactTargetIso_coefficient {G : C ⥤ D} [G.Additive]
    (α : F ⟶ G) {K J : CochainComplex.Plus C} (u : K ⟶ J)
    [QuasiIso u.hom] [∀ n : ℤ, Injective (J.obj.X n)] (n : ℤ) :
    (HA n).map ((Functor.whiskerRight α E).rightDerivedFunctorPlus.app (QC.obj K)) ≫
        (boundedModelDerivedExactTargetIso G E u n).hom =
      (boundedModelDerivedExactTargetIso F E u n).hom ≫
        E.map ((HD n).map (α.rightDerivedFunctorPlus.app (QC.obj K))) := by
  apply (cancel_epi (boundedInjectiveModelRightDerivedPlusCohomologyIso (F ⋙ E) u n).hom).1
  rw [← Category.assoc,
    ← boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient (F ⋙ E)
      (Functor.whiskerRight α E) u n,
    Category.assoc, boundedModelDerivedExactTargetIso_model]
  rw [← Category.assoc,
    E.mapHomologicalComplexHomologyIso_hom_naturality (.up ℤ) n
      ((α.mapHomologicalComplex (.up ℤ)).app J.obj),
    Category.assoc, ← E.map_comp,
    boundedInjectiveModelRightDerivedPlusCohomologyIso_coefficient F α u n,
    E.map_comp, ← Category.assoc, boundedModelDerivedExactTargetIso_model]

end CategoryTheory.Functor
