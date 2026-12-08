/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.CategoryHomology.BarBaseFunctoriality
public import MathlibExt.CategoryTheory.CategoryHomology.BarBaseHomotopy
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Original coefficient maps for an adjunction

The inverse to the coefficient-bar base map of a right adjoint uses the
coefficient functor on the unit, followed by the left-adjoint base map.
The unit and counit coefficient transformations retain the actual functor
unitors and associators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe uX vX uW vW uV vV

namespace CategoryTheory.CategoryHomology

variable {X : Type uX} [Category.{vX} X]
variable {W : Type uW} [Category.{vW} W]
variable {V : Type uV} [Category.{vV} V]
variable {L : X ⥤ W} {g : W ⥤ X}

/-- The actual forward coefficient transport on the adjunction unit,
with the original source unitor and target associator. -/
def coefficientAdjunctionUnitMap (adj : L ⊣ g) (N : X ⥤ V) :
    N ⟶ L ⋙ (g ⋙ N) :=
  (Functor.leftUnitor N).inv ≫ Functor.whiskerRight adj.unit N ≫
    (Functor.associator L g N).hom

/-- The unit transport applies the coefficient functor to the actual unit arrow. -/
@[simp]
theorem coefficientAdjunctionUnitMap_app (adj : L ⊣ g) (N : X ⥤ V) (x : X) :
    (coefficientAdjunctionUnitMap adj N).app x = N.map (adj.unit.app x) := by
  simp only [coefficientAdjunctionUnitMap, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id]

/-- The repeated unit transport on right-adjoint coefficients, with the
actual associator needed by the counit composite. -/
def coefficientAdjunctionRepeatedUnitMap (adj : L ⊣ g) (N : X ⥤ V) :
    g ⋙ N ⟶ (g ⋙ L) ⋙ (g ⋙ N) :=
  Functor.whiskerLeft g (coefficientAdjunctionUnitMap adj N) ≫
    (Functor.associator g L (g ⋙ N)).inv

/-- The repeated unit transports the same coefficient by the unit at `g w`. -/
@[simp]
theorem coefficientAdjunctionRepeatedUnitMap_app
    (adj : L ⊣ g) (N : X ⥤ V) (w : W) :
    (coefficientAdjunctionRepeatedUnitMap adj N).app w =
      N.map (adj.unit.app (g.obj w)) := by
  simp only [coefficientAdjunctionRepeatedUnitMap, NatTrans.comp_app,
    Functor.whiskerLeft_app, coefficientAdjunctionUnitMap_app,
    Functor.associator_inv_app, Category.comp_id]

/-- Composing the repeated unit with the original associator recovers the
whiskered unit transport. -/
theorem coefficientAdjunctionRepeatedUnitMap_comp_associator
    (adj : L ⊣ g) (N : X ⥤ V) :
    coefficientAdjunctionRepeatedUnitMap adj N ≫
        (Functor.associator g L (g ⋙ N)).hom =
      Functor.whiskerLeft g (coefficientAdjunctionUnitMap adj N) := by
  unfold coefficientAdjunctionRepeatedUnitMap
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The coefficient images of the unit and counit satisfy the actual right
triangle; neither image is assumed invertible. -/
theorem coefficientAdjunctionRepeatedUnitMap_comp_counit
    (adj : L ⊣ g) (N : X ⥤ V) :
    coefficientAdjunctionRepeatedUnitMap adj N ≫
        Functor.whiskerRight adj.counit (g ⋙ N) ≫
          (Functor.leftUnitor (g ⋙ N)).hom =
      𝟙 (g ⋙ N) := by
  apply NatTrans.ext
  funext w
  simp only [NatTrans.comp_app, coefficientAdjunctionRepeatedUnitMap_app,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    NatTrans.id_app, Functor.comp_map]
  have hTriangle : N.map (adj.unit.app (g.obj w)) ≫
      N.map (g.map (adj.counit.app w)) = 𝟙 (N.obj (g.obj w)) :=
    (N.map_comp (adj.unit.app (g.obj w)) (g.map (adj.counit.app w))).symm.trans
      ((congrArg (fun f : g.obj w ⟶ g.obj w => N.map f)
        (adj.right_triangle_components w)).trans (N.map_id (g.obj w)))
  change N.map (adj.unit.app (g.obj w)) ≫
      (N.map (g.map (adj.counit.app w)) ≫ 𝟙 (N.obj (g.obj w))) =
    𝟙 (N.obj (g.obj w))
  exact (Category.assoc (N.map (adj.unit.app (g.obj w)))
    (N.map (g.map (adj.counit.app w))) (𝟙 (N.obj (g.obj w)))).symm.trans
      ((congrArg (fun f : N.obj (g.obj w) ⟶ N.obj (g.obj w) =>
        f ≫ 𝟙 (N.obj (g.obj w))) hTriangle).trans
          (Category.comp_id (𝟙 (N.obj (g.obj w)))))

section Bar

variable [HasCoproducts.{max uX vX} V] [HasCoproducts.{max uW vW} V]

/-- The constructed inverse simplicial map for the original coefficient-bar
base map of the right adjoint. Its unit coefficient transport is forward. -/
noncomputable def coefficientBarAdjunctionInverseSimplicialMap
    (adj : L ⊣ g) (N : X ⥤ V) :
    coefficientBarSimplicial N ⟶ coefficientBarSimplicial (g ⋙ N) :=
  coefficientBarSimplicialMap (coefficientAdjunctionUnitMap adj N) ≫
    coefficientBarBaseSimplicialMap L (g ⋙ N)

/-- Every source-chain summand of the constructed inverse keeps the actual
left-adjoint chain and transports its first coefficient by `N(unit)`. -/
@[reassoc]
theorem coefficientBarAdjunctionInverseSimplicialMap_generator
    (adj : L ⊣ g) (N : X ⥤ V) {n : ℕ} (c : ComposableArrows X n) :
    coefficientBarι N c ≫
        (coefficientBarAdjunctionInverseSimplicialMap adj N).app (op ⦋n⦌) =
      N.map (adj.unit.app c.left) ≫
        coefficientBarι (g ⋙ N) ((L.mapComposableArrows n).obj c) := by
  change coefficientBarι N c ≫
      (coefficientBarMap (coefficientAdjunctionUnitMap adj N) n ≫
        coefficientBarBaseMap L (g ⋙ N) n) = _
  rw [← Category.assoc, coefficientBarι_map,
    coefficientAdjunctionUnitMap_app, Category.assoc, coefficientBarι_baseMap]

/-- The inverse followed by the original base map is the unit coefficient
map followed by the original composite-functor base map. -/
theorem coefficientBarAdjunctionInverseSimplicialMap_comp_base
    (adj : L ⊣ g) (N : X ⥤ V) :
    coefficientBarAdjunctionInverseSimplicialMap adj N ≫
        coefficientBarBaseSimplicialMap g N =
      coefficientBarSimplicialMap (Functor.leftUnitor N).inv ≫
        coefficientBarSimplicialMap (Functor.whiskerRight adj.unit N) ≫
          coefficientBarBaseSimplicialMap (L ⋙ g) N := by
  let B := coefficientBarSimplicialFunctor (C := X) (A := V)
  have hMap : coefficientBarSimplicialMap (coefficientAdjunctionUnitMap adj N) =
      coefficientBarSimplicialMap (Functor.leftUnitor N).inv ≫
        coefficientBarSimplicialMap (Functor.whiskerRight adj.unit N) ≫
          coefficientBarSimplicialMap (Functor.associator L g N).hom := by
    change B.map ((Functor.leftUnitor N).inv ≫
        Functor.whiskerRight adj.unit N ≫ (Functor.associator L g N).hom) =
      B.map (Functor.leftUnitor N).inv ≫
        B.map (Functor.whiskerRight adj.unit N) ≫ B.map (Functor.associator L g N).hom
    rw [B.map_comp, B.map_comp]
  unfold coefficientBarAdjunctionInverseSimplicialMap
  rw [hMap]
  simp only [Category.assoc]
  rw [← coefficientBarBaseSimplicialMap_comp L g N]

/-- The original base map followed by the inverse is the repeated unit
coefficient map followed by the original right-left composite base map. -/
theorem base_comp_coefficientBarAdjunctionInverseSimplicialMap
    (adj : L ⊣ g) (N : X ⥤ V) :
    coefficientBarBaseSimplicialMap g N ≫
        coefficientBarAdjunctionInverseSimplicialMap adj N =
      coefficientBarSimplicialMap (coefficientAdjunctionRepeatedUnitMap adj N) ≫
        coefficientBarBaseSimplicialMap (g ⋙ L) (g ⋙ N) := by
  let B := coefficientBarSimplicialFunctor (C := W) (A := V)
  have hMap :
      coefficientBarSimplicialMap (coefficientAdjunctionRepeatedUnitMap adj N) ≫
          coefficientBarSimplicialMap (Functor.associator g L (g ⋙ N)).hom =
        coefficientBarSimplicialMap
          (Functor.whiskerLeft g (coefficientAdjunctionUnitMap adj N)) := by
    change B.map (coefficientAdjunctionRepeatedUnitMap adj N) ≫
        B.map (Functor.associator g L (g ⋙ N)).hom =
      B.map (Functor.whiskerLeft g (coefficientAdjunctionUnitMap adj N))
    rw [← B.map_comp, coefficientAdjunctionRepeatedUnitMap_comp_associator]
  symm
  rw [coefficientBarBaseSimplicialMap_comp g L (g ⋙ N)]
  calc
    coefficientBarSimplicialMap (coefficientAdjunctionRepeatedUnitMap adj N) ≫
        (coefficientBarSimplicialMap (Functor.associator g L (g ⋙ N)).hom ≫
          coefficientBarBaseSimplicialMap g (L ⋙ (g ⋙ N)) ≫
            coefficientBarBaseSimplicialMap L (g ⋙ N)) =
      (coefficientBarSimplicialMap (coefficientAdjunctionRepeatedUnitMap adj N) ≫
        coefficientBarSimplicialMap (Functor.associator g L (g ⋙ N)).hom) ≫
          coefficientBarBaseSimplicialMap g (L ⋙ (g ⋙ N)) ≫
            coefficientBarBaseSimplicialMap L (g ⋙ N) := by
      simp only [Category.assoc]
    _ = coefficientBarSimplicialMap
          (Functor.whiskerLeft g (coefficientAdjunctionUnitMap adj N)) ≫
        coefficientBarBaseSimplicialMap g (L ⋙ (g ⋙ N)) ≫
          coefficientBarBaseSimplicialMap L (g ⋙ N) := by rw [hMap]
    _ = (coefficientBarBaseSimplicialMap g N ≫
        coefficientBarSimplicialMap (coefficientAdjunctionUnitMap adj N)) ≫
          coefficientBarBaseSimplicialMap L (g ⋙ N) := by
      rw [← Category.assoc, coefficientBarSimplicialMap_base_naturality]
    _ = coefficientBarBaseSimplicialMap g N ≫
        coefficientBarAdjunctionInverseSimplicialMap adj N :=
      Category.assoc _ _ _

end Bar

section Alternating

variable [HasCoproducts.{max uX vX} V] [HasCoproducts.{max uW vW} V]
variable [Preadditive V]

/-- The unit gives the actual identity-to-inverse-forward homotopy on
alternating chains, through its forward coefficient transport. -/
noncomputable def coefficientBarAdjunctionUnitChainHomotopy
    (adj : L ⊣ g) (N : X ⥤ V) :
    _root_.Homotopy
      (𝟙 (coefficientBarComplex N))
      ((AlgebraicTopology.alternatingFaceMapComplex V).map
          (coefficientBarAdjunctionInverseSimplicialMap adj N) ≫
        coefficientBarBaseComplexMap g N) := by
  let K := AlgebraicTopology.alternatingFaceMapComplex V
  let B := coefficientBarSimplicialFunctor (C := X) (A := V)
  let u := coefficientBarSimplicialMap (Functor.leftUnitor N).inv
  let H := ((coefficientBarBaseSimplicialHomotopyOfNatTrans adj.unit N).toChainHomotopy).compLeft
    (K.map u)
  have hLeft : K.map u ≫ K.map (coefficientBarBaseSimplicialMap (𝟭 X) N) =
      𝟙 (coefficientBarComplex N) := by
    change K.map u ≫ K.map (coefficientBarBaseSimplicialMap (𝟭 X) N) =
      𝟙 (K.obj (B.obj N))
    rw [← K.map_comp, coefficientBarBaseSimplicialMap_id]
    change K.map (B.map (Functor.leftUnitor N).inv ≫
      B.map (Functor.leftUnitor N).hom) = _
    rw [← B.map_comp, Iso.inv_hom_id, B.map_id, K.map_id]
  have hRight : K.map u ≫ K.map
        (coefficientBarSimplicialMap (Functor.whiskerRight adj.unit N) ≫
          coefficientBarBaseSimplicialMap (L ⋙ g) N) =
      K.map (coefficientBarAdjunctionInverseSimplicialMap adj N) ≫
        coefficientBarBaseComplexMap g N := by
    rw [← K.map_comp, ← coefficientBarAdjunctionInverseSimplicialMap_comp_base]
    exact K.map_comp _ _
  exact (_root_.Homotopy.ofEq hLeft.symm).trans
    (H.trans (_root_.Homotopy.ofEq hRight))

/-- The counit and the actual right triangle give the original
forward-inverse-to-identity homotopy on alternating chains. -/
noncomputable def coefficientBarAdjunctionCounitChainHomotopy
    (adj : L ⊣ g) (N : X ⥤ V) :
    _root_.Homotopy
      (coefficientBarBaseComplexMap g N ≫
        (AlgebraicTopology.alternatingFaceMapComplex V).map
          (coefficientBarAdjunctionInverseSimplicialMap adj N))
      (𝟙 (coefficientBarComplex (g ⋙ N))) := by
  let K := AlgebraicTopology.alternatingFaceMapComplex V
  let B := coefficientBarSimplicialFunctor (C := W) (A := V)
  let ξ := coefficientBarSimplicialMap (coefficientAdjunctionRepeatedUnitMap adj N)
  let H := ((coefficientBarBaseSimplicialHomotopyOfNatTrans adj.counit
    (g ⋙ N)).toChainHomotopy).compLeft (K.map ξ)
  have hLeft : K.map ξ ≫ K.map
        (coefficientBarBaseSimplicialMap (g ⋙ L) (g ⋙ N)) =
      coefficientBarBaseComplexMap g N ≫
        K.map (coefficientBarAdjunctionInverseSimplicialMap adj N) := by
    rw [← K.map_comp, ← base_comp_coefficientBarAdjunctionInverseSimplicialMap]
    exact K.map_comp _ _
  have hCoefficient : ξ ≫
        coefficientBarSimplicialMap (Functor.whiskerRight adj.counit (g ⋙ N)) ≫
          coefficientBarSimplicialMap (Functor.leftUnitor (g ⋙ N)).hom =
      𝟙 (coefficientBarSimplicial (g ⋙ N)) := by
    change B.map (coefficientAdjunctionRepeatedUnitMap adj N) ≫
        B.map (Functor.whiskerRight adj.counit (g ⋙ N)) ≫
          B.map (Functor.leftUnitor (g ⋙ N)).hom = 𝟙 (B.obj (g ⋙ N))
    rw [← B.map_comp, ← B.map_comp,
      coefficientAdjunctionRepeatedUnitMap_comp_counit, B.map_id]
  have hRight : K.map ξ ≫ K.map
        (coefficientBarSimplicialMap (Functor.whiskerRight adj.counit (g ⋙ N)) ≫
          coefficientBarBaseSimplicialMap (𝟭 W) (g ⋙ N)) =
      𝟙 (coefficientBarComplex (g ⋙ N)) := by
    change K.map ξ ≫ K.map
        (coefficientBarSimplicialMap (Functor.whiskerRight adj.counit (g ⋙ N)) ≫
          coefficientBarBaseSimplicialMap (𝟭 W) (g ⋙ N)) =
      𝟙 (K.obj (coefficientBarSimplicial (g ⋙ N)))
    rw [← K.map_comp, coefficientBarBaseSimplicialMap_id, hCoefficient, K.map_id]
  exact (_root_.Homotopy.ofEq hLeft.symm).trans
    (H.trans (_root_.Homotopy.ofEq hRight))

/-- The original coefficient-bar base map of the right adjoint is the
forward map of the constructed alternating-chain homotopy equivalence. -/
noncomputable def coefficientBarHomotopyEquivOfAdjunction
    (adj : L ⊣ g) (N : X ⥤ V) :
    _root_.HomotopyEquiv (coefficientBarComplex (g ⋙ N)) (coefficientBarComplex N) where
  hom := coefficientBarBaseComplexMap g N
  inv := (AlgebraicTopology.alternatingFaceMapComplex V).map
    (coefficientBarAdjunctionInverseSimplicialMap adj N)
  homotopyHomInvId := coefficientBarAdjunctionCounitChainHomotopy adj N
  homotopyInvHomId := (coefficientBarAdjunctionUnitChainHomotopy adj N).symm

/-- The forward homotopy-equivalence map is the same original alternating base map. -/
@[simp]
theorem coefficientBarHomotopyEquivOfAdjunction_hom
    (adj : L ⊣ g) (N : X ⥤ V) :
    (coefficientBarHomotopyEquivOfAdjunction adj N).hom =
      coefficientBarBaseComplexMap g N :=
  rfl

end Alternating

section Abelian

variable [HasCoproducts.{max uX vX} V] [HasCoproducts.{max uW vW} V]
variable [Abelian V]

/-- The original alternating coefficient base map of a right adjoint is a
quasi-isomorphism for every covariant coefficient functor. -/
theorem coefficientBarBaseComplexMap_quasiIso_of_adjunction
    (adj : L ⊣ g) (N : X ⥤ V) : QuasiIso (coefficientBarBaseComplexMap g N) := by
  change QuasiIso (coefficientBarHomotopyEquivOfAdjunction adj N).hom
  exact (coefficientBarHomotopyEquivOfAdjunction adj N).quasiIso_hom

/-- The actual normalized coefficient base map of a right adjoint is a
quasi-isomorphism, through the genuine natural normalized inclusion. -/
theorem normalizedCoefficientBarBaseMap_quasiIso_of_adjunction
    (adj : L ⊣ g) (N : X ⥤ V) :
    QuasiIso ((AlgebraicTopology.normalizedMooreComplex V).map
      (coefficientBarBaseSimplicialMap g N)) := by
  let K := AlgebraicTopology.alternatingFaceMapComplex V
  let K' := AlgebraicTopology.normalizedMooreComplex V
  let b := coefficientBarBaseSimplicialMap g N
  let iSource := AlgebraicTopology.inclusionOfMooreComplexMap
    (coefficientBarSimplicial (g ⋙ N))
  let iTarget := AlgebraicTopology.inclusionOfMooreComplexMap (coefficientBarSimplicial N)
  let _ : QuasiIso (K.map b) := coefficientBarBaseComplexMap_quasiIso_of_adjunction adj N
  let _ : QuasiIso iSource :=
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := coefficientBarSimplicial (g ⋙ N))).quasiIso_hom
  let _ : QuasiIso iTarget :=
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := coefficientBarSimplicial N)).quasiIso_hom
  have hSquare : K'.map b ≫ iTarget = iSource ≫ K.map b :=
    (AlgebraicTopology.inclusionOfMooreComplex (A := V)).naturality b
  let _ : QuasiIso (K'.map b ≫ iTarget) := by
    rw [hSquare]
    infer_instance
  exact quasiIso_of_comp_right (K'.map b) iTarget

/-- Normalized coefficient homology is preserved by the original base map
of a right adjoint, with its actual induced map in every natural degree. -/
noncomputable def coefficientHomologyIsoOfAdjunction
    (adj : L ⊣ g) (N : X ⥤ V) (n : ℕ) :
    homologyWithCoefficients (g ⋙ N) n ≅ homologyWithCoefficients N n := by
  let b := (AlgebraicTopology.normalizedMooreComplex V).map
    (coefficientBarBaseSimplicialMap g N)
  let _ : QuasiIso b := normalizedCoefficientBarBaseMap_quasiIso_of_adjunction adj N
  exact isoOfQuasiIsoAt b n

/-- The normalized homology isomorphism uses homology of the original normalized base map. -/
theorem coefficientHomologyIsoOfAdjunction_hom
    (adj : L ⊣ g) (N : X ⥤ V) (n : ℕ) :
    (coefficientHomologyIsoOfAdjunction adj N n).hom =
      HomologicalComplex.homologyMap
        ((AlgebraicTopology.normalizedMooreComplex V).map
          (coefficientBarBaseSimplicialMap g N)) n :=
  rfl

/-- The original normalized adjunction comparison is natural in every
coefficient transformation, through the same base and coefficient maps. -/
theorem coefficientHomologyIsoOfAdjunction_hom_naturality
    (adj : L ⊣ g) {N N' : X ⥤ V} (α : N ⟶ N') (n : ℕ) :
    (homologyWithCoefficientsFunctor (C := W) (A := V) n).map
        (Functor.whiskerLeft g α) ≫
      (coefficientHomologyIsoOfAdjunction adj N' n).hom =
        (coefficientHomologyIsoOfAdjunction adj N n).hom ≫
          (homologyWithCoefficientsFunctor (C := X) (A := V) n).map α := by
  let K := AlgebraicTopology.normalizedMooreComplex V
  let H := HomologicalComplex.homologyFunctor V (ComplexShape.down ℕ) n
  rw [coefficientHomologyIsoOfAdjunction_hom, coefficientHomologyIsoOfAdjunction_hom]
  change H.map (K.map (coefficientBarSimplicialMap (Functor.whiskerLeft g α))) ≫
      H.map (K.map (coefficientBarBaseSimplicialMap g N')) =
    H.map (K.map (coefficientBarBaseSimplicialMap g N)) ≫
      H.map (K.map (coefficientBarSimplicialMap α))
  rw [← H.map_comp, ← H.map_comp, ← K.map_comp, ← K.map_comp]
  exact congrArg (fun f => H.map (K.map f))
    (coefficientBarSimplicialMap_base_naturality g α)

end Abelian

end CategoryTheory.CategoryHomology

end
