/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Linear
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ResolutionComparison
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.CategoryTheory.Linear.Yoneda.Limits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# Right-derived linear Coyoneda computes native linear Ext

The actual linear Hom functor is derived in the second argument. Exact native
forgetting identifies its underlying right-derived groups with the existing
preadditive DerivedCoyoneda engine. Naturality at scalar identity maps and the
native Ext scalar formula prove linearity; no Ext group or comparison engine
is recreated. The source category and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe t u v

namespace CategoryTheory.Abelian

variable (R : Type t) [CommRing R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

variable [HasInjectiveResolutions C] [HasExt.{v} C]

/-- Exact native forgetting reaches the existing additive Coyoneda/Ext comparison. -/
def rightDerivedLinearCoyonedaForgetIso (X : C) (n : ℕ) :
    (((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n) ⋙
        forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      extFunctorObj X n :=
  (Functor.rightDerivedCompIso ((linearCoyoneda R C).obj (Opposite.op X))
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) n).symm ≪≫
    rightDerivedCoyonedaIsoExtFunctorObj X n

/-- The actual comparison is R-linear, by naturality at r times the identity. -/
def rightDerivedLinearCoyonedaObjEquiv (X Y : C) (n : ℕ) :
    (((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n).obj Y ≃ₗ[R]
      Ext X Y n := by
  let F := (linearCoyoneda R C).obj (Opposite.op X)
  let e := rightDerivedLinearCoyonedaForgetIso R X n
  let ea := (e.app Y).addCommGroupIsoToAddEquiv
  refine { ea with map_smul' := ?_ }
  intro r z
  have h := ConcreteCategory.congr_hom (e.hom.naturality (r • 𝟙 Y)) z
  have hr : ((F.rightDerived n).map (r • 𝟙 Y)).hom z = r • z := by
    rw [Functor.map_smul, Functor.map_id]
    rfl
  change ea (((F.rightDerived n).map (r • 𝟙 Y)).hom z) =
      (ea z).comp (Ext.mk₀ (r • 𝟙 Y)) (add_zero n) at h
  rw [hr] at h
  exact h.trans (Ext.smul_eq_comp_mk₀ (ea z) r).symm

/-- The linear comparison has exactly the original additive engine's value. -/
@[simp]
theorem rightDerivedLinearCoyonedaObjEquiv_apply (X Y : C) (n : ℕ)
    (z : (((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n).obj Y) :
    rightDerivedLinearCoyonedaObjEquiv R X Y n z =
      ((rightDerivedLinearCoyonedaForgetIso R X n).hom.app Y).hom z := rfl

/-- The comparison intertwines native derived coefficient maps with Ext postcomposition. -/
theorem rightDerivedLinearCoyonedaObjEquiv_naturality
    (X : C) {Y Y' : C} (f : Y ⟶ Y') (n : ℕ)
    (z : (((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n).obj Y) :
    rightDerivedLinearCoyonedaObjEquiv R X Y' n
        (((((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n).map f).hom z) =
      (rightDerivedLinearCoyonedaObjEquiv R X Y n z).comp (Ext.mk₀ f) (add_zero n) := by
  let F := (linearCoyoneda R C).obj (Opposite.op X)
  let e := rightDerivedLinearCoyonedaForgetIso R X n
  let ea := (e.app Y).addCommGroupIsoToAddEquiv
  let ea' := (e.app Y').addCommGroupIsoToAddEquiv
  have h := ConcreteCategory.congr_hom (e.hom.naturality f) z
  change ea' (((F.rightDerived n).map f).hom z) =
      (ea z).comp (Ext.mk₀ f) (add_zero n) at h
  change ea' (((F.rightDerived n).map f).hom z) =
      (ea z).comp (Ext.mk₀ f) (add_zero n)
  exact h

/-- The actual native linear Hom derived functor is naturally native linear Ext. -/
def rightDerivedLinearCoyonedaIsoExtFunctorObj (X : C) (n : ℕ) :
    ((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n ≅
      linearExtFunctorObj R X n := by
  let F : C ⥤ ModuleCat.{v} R :=
    ((linearCoyoneda R C).obj (Opposite.op X)).rightDerived n
  let G : C ⥤ ModuleCat.{v} R := linearExtFunctorObj R X n
  let eApp (Y : C) : F.obj Y ≅ G.obj Y :=
    (rightDerivedLinearCoyonedaObjEquiv R X Y n).toModuleIso
  have he : ∀ {Y Y' : C} (f : Y ⟶ Y'),
      F.map f ≫ (eApp Y').hom = (eApp Y).hom ≫ G.map f := by
    intro Y Y' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change rightDerivedLinearCoyonedaObjEquiv R X Y' n ((F.map f).hom z) =
      (rightDerivedLinearCoyonedaObjEquiv R X Y n z).comp (Ext.mk₀ f) (add_zero n)
    exact rightDerivedLinearCoyonedaObjEquiv_naturality R X f n z
  exact NatIso.ofComponents (F := F) (G := G) eApp he

end CategoryTheory.Abelian
