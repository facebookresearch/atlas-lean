/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierDegeneracies
public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierMultiplications
public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierEndpointFaces
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# The whole original bimodule-bar carrier comparison

The constructed degree comparisons commute with every original face and
degeneracy. The original simplex-category generation theorem then gives
naturality for every simplex operator. This constructs an actual
simplicial isomorphism from the forgotten structured bimodule bar to the
original monoidal bar, naturally in both complete bimodule maps.

All original outer actions remain in the structured source bar. The
comparison forgets those actions; it does not infer structured cofibrancy
from carrier cofibrancy, or assume a bar contraction or weak comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarSimplicialComparison

open CategoryTheory MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A B D : Mon C)

/-- Forget the actual outer actions without changing any original index or module map. -/
def forgottenBarFunctor : Bimod A B × Bimod B D ⥤ SimplicialObject C :=
  BareStrictBar.barFunctor A B D ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ (Bimod A D) C).obj
      (Bimod.forget (B := D) A)

/-- Every original public face agrees under the constructed degree comparison. -/
@[reassoc]
theorem faces_intertwine (N : Bimod A B) (M : Bimod B D) (n : ℕ)
    (i : Fin (n + 2)) :
    ((BareStrictBar.bar A B D N M).δ i).hom ≫ (degreeIso A B D N M n).hom =
      (degreeIso A B D N M (n + 1)).hom ≫
        (BareBarMonoidalCoefficients.bar A B D N M).δ i := by
  refine Fin.cases (BareBarCarrierEndpointFaces.first_face_intertwines A B D N M n)
    (fun j => ?_) i
  refine Fin.lastCases (BareBarCarrierEndpointFaces.last_face_intertwines A B D N M n)
    (fun k => ?_) j
  change ((BareStrictBar.bar A B D N M).δ k.succ.castSucc).hom ≫
      (degreeIso A B D N M n).hom =
    (degreeIso A B D N M (n + 1)).hom ≫
      (BareBarMonoidalCoefficients.bar A B D N M).δ k.succ.castSucc
  rw [BareBarMonoidalCoefficients.interior_face]
  exact BareBarCarrierMultiplications.bar_interior_face_intertwines A B D N M n k

/-- Every original public degeneracy agrees under the constructed degree comparison. -/
@[reassoc]
theorem degeneracies_intertwine (N : Bimod A B) (M : Bimod B D) (n : ℕ)
    (i : Fin (n + 1)) :
    ((BareStrictBar.bar A B D N M).σ i).hom ≫ (degreeIso A B D N M (n + 1)).hom =
      (degreeIso A B D N M n).hom ≫
        (BareBarMonoidalCoefficients.bar A B D N M).σ i := by
  rw [BareBarMonoidalCoefficients.degeneracy]
  exact BareBarCarrierDegeneracies.bar_degeneracy_intertwines A B D N M n i

/-- The full degree comparison at an arbitrary original simplex object. -/
def componentIso (N : Bimod A B) (M : Bimod B D) (q : SimplexCategoryᵒᵖ) :
    ((forgottenBarFunctor A B D).obj (N, M)).obj q ≅
      (BareBarMonoidalCoefficients.bar A B D N M).obj q := by
  obtain ⟨q⟩ := q
  exact degreeIso A B D N M q.len

/-- All original simplex operators, rather than only the generators,
commute with the full constructed comparison. -/
def comparisonIso (N : Bimod A B) (M : Bimod B D) :
    (forgottenBarFunctor A B D).obj (N, M) ≅
      BareBarMonoidalCoefficients.bar A B D N M :=
  NatIso.ofComponents (componentIso A B D N M) (fun {q r} f => by
    let P : MorphismProperty SimplexCategoryᵒᵖ :=
      MorphismProperty.naturalityProperty
        (fun j => (componentIso A B D N M j).hom)
    let _ : P.IsMultiplicative := inferInstance
    have hP : P.unop = ⊤ := SimplexCategory.morphismProperty_eq_top P.unop
      (fun {n} i => by
        change ((BareStrictBar.bar A B D N M).δ i).hom ≫
            (degreeIso A B D N M n).hom =
          (degreeIso A B D N M (n + 1)).hom ≫
            (BareBarMonoidalCoefficients.bar A B D N M).δ i
        exact faces_intertwine A B D N M n i)
      (fun {n} i => by
        change ((BareStrictBar.bar A B D N M).σ i).hom ≫
            (degreeIso A B D N M (n + 1)).hom =
          (degreeIso A B D N M n).hom ≫
            (BareBarMonoidalCoefficients.bar A B D N M).σ i
        exact degeneracies_intertwine A B D N M n i)
    have hf : P.unop f.unop := by
      rw [hP]
      trivial
    exact hf)

/-- The full comparison retains the exact original degree map. -/
theorem comparisonIso_hom_app (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (comparisonIso A B D N M).hom.app (op ⦋n⦌) =
      (degreeIso A B D N M n).hom := rfl

/-- Its inverse retains the same actual inverse degree map. -/
theorem comparisonIso_inv_app (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (comparisonIso A B D N M).inv.app (op ⦋n⦌) =
      (degreeIso A B D N M n).inv := rfl

/-- The structured source bar keeps both original coefficient maps in its complete degree map. -/
theorem sourceParameter_map_app {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') (n : ℕ) :
    (((BareStrictBar.barFunctor A B D).map
      (X := (N, M)) (Y := (N', M')) (f, g)).app (op ⦋n⦌)).hom =
      ((Monad.monadPow (BareBarModules.monad A B) n).map
        ((leftModuleFunctor A B).map f)).hom ⊗ₘ g.hom := by
  change (((Monad.twoSidedBarHom (BareBarModules.rightModuleMap A B D g)
      (𝟙 (BareBarModules.leftModule A B))).app (op ⦋n⦌)).app N ≫
    (Monad.barObj (BareBarModules.monad A B) (BareBarModules.rightModule A B D M')
      (BareBarModules.leftModule A B) n).map f).hom = _
  rw [Bimod.comp_hom', Monad.twoSidedBarHom_app_app_op_mk]
  simp only [Monad.Algebra.id_f, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  change ((BareBarModules.targetMap A B D g).app
      ((Monad.monadPow (BareBarModules.monad A B) n).obj (toLeftModule N))).hom ≫
    ((BareBarModules.targetFunctor A B D M').map
      ((Monad.monadPow (BareBarModules.monad A B) n).map
        ((leftModuleFunctor A B).map f))).hom = _
  rw [BareBarModules.targetMap_hom, BareBarModules.targetFunctor_map_hom]
  exact (tensorHom_def'
    (((Monad.monadPow (BareBarModules.monad A B) n).map
      ((leftModuleFunctor A B).map f)).hom) g.hom).symm

/-- The actual whole simplicial comparison is natural in both complete original bimodule maps. -/
def functorIso : forgottenBarFunctor A B D ≅ BareBarMonoidalCoefficients.barFunctor A B D :=
  NatIso.ofComponents (fun p => comparisonIso A B D p.1 p.2) (fun {p p'} f => by
    apply NatTrans.ext
    funext q
    obtain ⟨q⟩ := q
    change (((BareStrictBar.barFunctor A B D).map (f.1, f.2)).app (op q)).hom ≫
        (degreeIso A B D p'.1 p'.2 q.len).hom =
      (degreeIso A B D p.1 p.2 q.len).hom ≫
        ((BareBarMonoidalCoefficients.barFunctor A B D).map (f.1, f.2)).app (op q)
    rw [sourceParameter_map_app, BareBarMonoidalCoefficients.barFunctor_map_app]
    exact groupingIso_naturality A B q.len ((leftModuleFunctor A B).map f.1) f.2.hom)

end Bimod.BareBarSimplicialComparison
