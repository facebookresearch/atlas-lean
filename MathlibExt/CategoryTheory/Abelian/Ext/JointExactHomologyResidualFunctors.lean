/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualSequenceNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyEndObstruction

/-!
# Actual residual quotient and earned exact-sequence functors

Original residual quotient maps retain identity, composition, and addition.
They give an additive module-valued functor without a left cycle-lifting
assumption. A family of actual original left cycle lifts additionally gives
the native residual exact-sequence functor; its maps retain the original
source, two target, and residual quotient coordinates.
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
  {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **The actual residual quotient map retains the original identity.**
For coefficient ring `A`, actual `F,G,r,m,S,q`, its native representative is
the identity right target homology vector modulo the same original restricted image.

Source: native exact-image/target homology identities and actual quotient representatives.
-/
theorem jointExactHomologyResidualMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A))
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyResidualMap F G r (𝟙 S) m q = q := by
  refine Quotient.inductionOn' q ?_
  intro y
  change Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map G) m).map
    ((exactCoefficientFunctor G).mapShortComplex.map (𝟙 S))).hom y) = Submodule.Quotient.mk y
  rw [Functor.map_id, Functor.map_id] <;> rfl

/-- **The actual residual quotient map retains original ordered composition.**
For coefficient ring `A`, actual `F,G,r,m,b:S→T,c:T→U,q`, the right target
homology representative follows first `b` and then `c`, with actual restricted images preserved.

Source: native exact-image/target homology composition and actual quotient representatives.
-/
theorem jointExactHomologyResidualMap_comp
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (c : T ⟶ U)
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyResidualMap F G r (b ≫ c) m q =
      jointExactHomologyResidualMap F G r c m (jointExactHomologyResidualMap F G r b m q) := by
  refine Quotient.inductionOn' q ?_
  intro y
  change Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map G) m).map
    ((exactCoefficientFunctor G).mapShortComplex.map (b ≫ c))).hom y) =
      Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map c)).hom
          (((coefficientHomologyFunctor (r.map G) m).map
            ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y))
  rw [Functor.map_comp, Functor.map_comp] <;> rfl

/-- **The actual residual quotient map retains addition of original complex maps.**
For coefficient ring `A`, actual `F,G,r,m,b,c:S→T,q`, its value for `b+c` is the
sum of its actual quotient values. The exact-image complex square is checked componentwise.

Source: canonical exact coefficient-map additivity, native target homology additivity, and quotient.
-/
theorem jointExactHomologyResidualMap_add
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b c : S ⟶ T)
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyResidualMap F G r (b + c) m q =
      jointExactHomologyResidualMap F G r b m q + jointExactHomologyResidualMap F G r c m q := by
  letI := coefficientHomologyFunctor_isAdditive (A := A) (r.map G) m
  have hc : (exactCoefficientFunctor G).mapShortComplex.map (b + c) =
      (exactCoefficientFunctor G).mapShortComplex.map b +
        (exactCoefficientFunctor G).mapShortComplex.map c := by
    apply ShortComplex.hom_ext
    · exact (exactCoefficientFunctor G).map_add
    · exact (exactCoefficientFunctor G).map_add
    · exact (exactCoefficientFunctor G).map_add
  refine Quotient.inductionOn' q ?_
  intro y
  change (jointExactHomologyRightKernelImage F G r T m).mkQ
      (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map (b + c))).hom y) =
    (jointExactHomologyRightKernelImage F G r T m).mkQ
      (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y) +
    (jointExactHomologyRightKernelImage F G r T m).mkQ
      (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map c)).hom y)
  rw [hc, Functor.map_add]
  exact map_add _ _ _

/-- **Actual right residual quotients form a module-valued original-complex functor.**
For coefficient ring `A`, actual `F,G,r,m`, objects are `H_G/G_H(ker F_H)` and
maps are the earned original right quotient maps; no left cycle-lifting premise is required.

Source: actual restricted-image quotient maps and proved original identity/composition.
-/
def jointExactHomologyResidualFunctor :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{wE} A where
  obj S := ModuleCat.of A
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m)
  map b := ModuleCat.ofHom (jointExactHomologyResidualMap F G r b m)
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyResidualMap_id F G r m S
  map_comp b c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyResidualMap_comp F G r m b c

/-- **The actual residual quotient functor is additive on original complex morphisms.**
For coefficient ring `A`, actual `F,G,r,m`, its map on `b+c` is the sum of its
maps on `b,c`, by the earned original quotient representative formula.

Source: actual residual quotient-map additivity and native additive-functor class.
-/
instance jointExactHomologyResidualFunctor_additive :
    (jointExactHomologyResidualFunctor F G r m).Additive where
  map_add {S T b c} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyResidualMap_add F G r m b c

/-- **A family of original left cycle lifts gives the actual residual exact-sequence functor.**
For coefficient ring `A`, actual `F,G,r,m`, each original complex is equipped
with the displayed target-cycle lifts; its sequence and maps use the earned native construction.

Source: actual residual exact sequences and their proved original identity/composition maps.
-/
def jointExactHomologyResidualSequenceFunctor
    (hlift : ∀ S : ShortComplex (CoefficientObstructionDiagram C A),
      ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
        ∃ x : coefficientCycles r S m,
          z - exactCoefficientCycleLinearMap F r S m x ∈
            coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤
      ShortComplex (ModuleCat.{max wC (max wD wE)} A) where
  obj S := jointExactHomologyResidualSequence F G r S m (hlift S)
  map b := jointExactHomologyResidualSequenceMap F G r b m (hlift _) (hlift _)
  map_id S := jointExactHomologyResidualSequenceMap_id F G r m (hlift S)
  map_comp {S T U} b c :=
    jointExactHomologyResidualSequenceMap_comp F G r b m (hlift S) (hlift T) c (hlift U)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
