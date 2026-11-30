/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferential
public import MathlibExt.Algebra.Homology.GradedHomology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The canonical homology tensorator on zero-differential complexes

Tensor products of zero-differential nonnegative complexes have zero differentials.
The natural homology-to-degree comparison identifies their canonical cycle tensorator
with the tensor product of the degree comparisons. It therefore supplies an actual
tensorator isomorphism. This argument uses no flatness or Künneth result.

The zero-differential full subcategory inherits the monoidal structure on complexes.
Its restricted graded homology functor is strong monoidal, with the same canonical
unit and tensor maps as the ambient lax monoidal homology functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace HomologicalComplex.ZeroDifferential

variable {V : Type u} [Category.{v} V] [Preadditive V]
  [CategoryWithHomology V] [HasZeroObject V] [HasFiniteColimits V]
  [MonoidalCategory V] [MonoidalPreadditive V]
  [∀ X : V, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : V, PreservesFiniteColimits (tensorRight X)]

local notation "Ch" => ChainComplex V ℕ
local notation "Gr" => GradedObject ℕ V
local notation "c" => ComplexShape.down ℕ
local notation "H" => GradedHomology.homologyFunctor (V := V)

local instance : MonoidalCategory (GradedObject ℕ V) := GradedObject.monoidalCategory

omit [CategoryWithHomology V] in
private theorem first_differential_zero {K L : Ch} (hK : ZeroDifferential K)
    (p q n : ℕ) :
    mapBifunctor.d₁ K L (curriedTensor V) c p q n = 0 := by
  by_cases hp : (ComplexShape.down ℕ).Rel p ((ComplexShape.down ℕ).next p)
  · rw [mapBifunctor.d₁_eq' K L (curriedTensor V) c hp q n,
      hK p ((ComplexShape.down ℕ).next p), Functor.map_zero, zero_app, zero_comp, smul_zero]
  · exact mapBifunctor.d₁_eq_zero K L (curriedTensor V) c p q n hp

omit [CategoryWithHomology V] in
private theorem second_differential_zero {K L : Ch} (hL : ZeroDifferential L)
    (p q n : ℕ) :
    mapBifunctor.d₂ K L (curriedTensor V) c p q n = 0 := by
  by_cases hq : (ComplexShape.down ℕ).Rel q ((ComplexShape.down ℕ).next q)
  · rw [mapBifunctor.d₂_eq' K L (curriedTensor V) c p hq n,
      hL q ((ComplexShape.down ℕ).next q), Functor.map_zero, zero_comp, smul_zero]
  · exact mapBifunctor.d₂_eq_zero K L (curriedTensor V) c p q n hq

omit [CategoryWithHomology V] in
/-- The tensor product of zero-differential nonnegative complexes has zero
differentials, by the native two signed differential summands on its tensor total. -/
theorem tensor {K L : Ch} (hK : ZeroDifferential K) (hL : ZeroDifferential L) :
    ZeroDifferential (K ⊗ L) := by
  intro i j
  apply GradedObject.Monoidal.tensorObj_ext
  intro p q hpq
  change ιMapBifunctor K L (curriedTensor V) c p q i hpq ≫
    (mapBifunctor K L (curriedTensor V) c).d i j = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, first_differential_zero hK, second_differential_zero hL,
    zero_add]
  exact (CategoryTheory.Limits.comp_zero).symm

omit [CategoryWithHomology V] in
/-- The tensor unit complex is concentrated in degree zero, so all its
differentials are zero. -/
theorem unit : ZeroDifferential (𝟙_ Ch) := by
  intro i j
  change ((HomologicalComplex.single V c 0).obj (𝟙_ V)).d i j = 0
  simp only [single_obj_d]

omit [CategoryWithHomology V] in
/-- Zero-differential complexes form a monoidal full subcategory: the native unit
and tensor products satisfy the same structural zero-differential property. -/
instance objects_isMonoidal : (objects V c).IsMonoidal where
  prop_unit := unit
  prop_tensor _ _ hK hL := tensor hK hL

omit [CategoryWithHomology V] in
/-- The native degree-forgetting monoidal data, restricted to the zero-differential
category, give its raw degree functor a strong monoidal structure. Homology is not used. -/
noncomputable instance degrees_monoidal : (degrees V c).Monoidal := by
  letI : (HomologicalComplex.forget V c).Monoidal :=
    CategoryTheory.Monoidal.fromInducedMonoidal (HomologicalComplex.forget V c)
      (HomologicalComplex.Monoidal.inducingFunctorData V c)
  change ((objects V c).ι ⋙ HomologicalComplex.forget V c).Monoidal
  infer_instance

omit [CategoryWithHomology V] in
/-- The raw graded-object reconstruction is strong monoidal as the inverse of the
native degree equivalence. It does not select objects through a homology comparison. -/
noncomputable instance fromGraded_monoidal : (fromGraded V c).Monoidal := by
  let e := gradedEquivalence V c
  letI : e.inverse.Monoidal := degrees_monoidal (V := V)
  exact e.symm.inverseMonoidal

/-- The degreewise native homology isomorphisms assemble to a graded isomorphism
between the chosen homology of a zero-differential complex and its degree objects. -/
def gradedIso {K : Ch} (hK : ZeroDifferential K) :
    (GradedHomology.homologyFunctor (V := V)).obj K ≅ K.X :=
  GradedObject.isoMk _ _ (fun n => homologyIso hK n)

/-- On zero-differential factors, the canonical tensorator followed by the
homology-to-degree comparison equals the tensor of the two degree comparisons.
The final identity tensor comparison is the one used by the native complex monoidal data. -/
theorem tensorator_comparison {K L : Ch} (hK : ZeroDifferential K)
    (hL : ZeroDifferential L) :
    GradedHomology.tensorator K L ≫ (gradedIso (tensor hK hL)).hom =
      ((gradedIso hK).hom ⊗ₘ (gradedIso hL).hom) ≫
        ((HomologicalComplex.Monoidal.inducingFunctorData V c).μIso K L).hom := by
  funext n
  change GradedHomology.tensorator K L n ≫ (homologyIso (tensor hK hL) n).hom =
    GradedObject.Monoidal.tensorHom (gradedIso hK).hom (gradedIso hL).hom n ≫ 𝟙 _
  rw [Category.comp_id]
  apply GradedObject.Monoidal.tensorObj_ext
  intro p q hpq
  let _ : IsIso (K.homologyπ p) :=
    K.isIso_homologyπ ((ComplexShape.down ℕ).prev p) p rfl (hK ((ComplexShape.down ℕ).prev p) p)
  let _ : IsIso (L.homologyπ q) :=
    L.isIso_homologyπ ((ComplexShape.down ℕ).prev q) q rfl (hL ((ComplexShape.down ℕ).prev q) q)
  apply (cancel_epi (K.homologyπ p ⊗ₘ L.homologyπ q)).mp
  rw [GradedHomology.quotient_tensorator_assoc, projection_homologyIso,
    GradedHomology.cyclesPair_i, GradedObject.Monoidal.ι_tensorHom,
    tensorHom_comp_tensorHom_assoc, projection_homologyIso, projection_homologyIso]
  rfl

/-- The canonical tensorator isomorphism on zero-differential factors is obtained
from the two native graded homology comparisons and the inverse target comparison. -/
def tensoratorIso {K L : Ch} (hK : ZeroDifferential K) (hL : ZeroDifferential L) :
    (GradedHomology.homologyFunctor (V := V)).obj K ⊗
      (GradedHomology.homologyFunctor (V := V)).obj L ≅
        (GradedHomology.homologyFunctor (V := V)).obj (K ⊗ L) :=
  GradedObject.Monoidal.tensorIso (gradedIso hK) (gradedIso hL) ≪≫
    (HomologicalComplex.Monoidal.inducingFunctorData V c).μIso K L ≪≫
      (gradedIso (tensor hK hL)).symm

/-- The forward map of the zero-differential tensor isomorphism is the original
canonical cycle tensorator, by its cycle-projection characterization. -/
theorem tensoratorIso_hom {K L : Ch} (hK : ZeroDifferential K)
    (hL : ZeroDifferential L) :
    (tensoratorIso hK hL).hom = GradedHomology.tensorator K L := by
  apply (cancel_mono (gradedIso (tensor hK hL)).hom).mp
  simp only [tensoratorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change ((gradedIso hK).hom ⊗ₘ (gradedIso hL).hom) ≫
    ((HomologicalComplex.Monoidal.inducingFunctorData V c).μIso K L).hom ≫
      (gradedIso (tensor hK hL)).inv ≫ (gradedIso (tensor hK hL)).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]
  exact (tensorator_comparison hK hL).symm

/-- Structural zero differentials on both factors imply that the canonical
graded homology tensorator is invertible; no tensorator or Künneth premise is supplied. -/
theorem isIso_tensorator {K L : Ch} (hK : ZeroDifferential K)
    (hL : ZeroDifferential L) : IsIso (GradedHomology.tensorator K L) := by
  rw [← tensoratorIso_hom hK hL]
  infer_instance

/-- The zero-differential tensor isomorphisms are natural in both chain maps,
since their forward maps are the canonical natural cycle tensorators. -/
@[reassoc]
theorem tensoratorIso_naturality {K L K' L' : Ch}
    (hK : ZeroDifferential K) (hL : ZeroDifferential L)
    (hK' : ZeroDifferential K') (hL' : ZeroDifferential L')
    (f : K ⟶ K') (g : L ⟶ L') :
    ((GradedHomology.homologyFunctor (V := V)).map f ⊗ₘ
      (GradedHomology.homologyFunctor (V := V)).map g) ≫ (tensoratorIso hK' hL').hom =
      (tensoratorIso hK hL).hom ≫ (GradedHomology.homologyFunctor (V := V)).map (f ⊗ₘ g) := by
  rw [tensoratorIso_hom, tensoratorIso_hom]
  exact GradedHomology.tensorator_naturality f g

/--
Use the already proved canonical cycle tensorator and unit comparison for the ambient lax
monoidal homology structure.
-/
local instance ambientHomologyLax :
    (GradedHomology.homologyFunctor (V := V)).LaxMonoidal := GradedHomology.laxMonoidal

/-- Graded homology restricted to zero-differential complexes is strong monoidal.
Its actual unit comparison and tensorators are invertible by the single-unit
homology comparison and the structural zero-differential tensor theorem. -/
noncomputable instance homologyFunctor_monoidal : (homologyFunctor V c).Monoidal := by
  let F := homologyFunctor V c
  let _ : IsIso (Functor.LaxMonoidal.ε F) := by
    change IsIso (GradedHomology.unitMap (V := V) ≫
      (GradedHomology.homologyFunctor (V := V)).map (𝟙 (𝟙_ Ch)))
    rw [(GradedHomology.homologyFunctor (V := V)).map_id, Category.comp_id]
    infer_instance
  let _ : ∀ X Y : Complexes V c, IsIso (Functor.LaxMonoidal.μ F X Y) := by
    intro X Y
    change IsIso (GradedHomology.tensorator X.obj Y.obj ≫
      (GradedHomology.homologyFunctor (V := V)).map (𝟙 (X.obj ⊗ Y.obj)))
    rw [(GradedHomology.homologyFunctor (V := V)).map_id, Category.comp_id]
    exact isIso_tensorator X.property Y.property
  exact Functor.Monoidal.ofLaxMonoidal F

/-- The unit of restricted homology is the original canonical graded unit map. -/
theorem homologyFunctor_ε :
    Functor.LaxMonoidal.ε (homologyFunctor V c) = GradedHomology.unitMap (V := V) := by
  change GradedHomology.unitMap (V := V) ≫
    (GradedHomology.homologyFunctor (V := V)).map (𝟙 (𝟙_ Ch)) = _
  rw [(GradedHomology.homologyFunctor (V := V)).map_id, Category.comp_id]

/-- The tensor map of restricted homology is the original canonical cycle tensorator. -/
theorem homologyFunctor_μ (K L : Complexes V c) :
    Functor.LaxMonoidal.μ (homologyFunctor V c) K L =
      GradedHomology.tensorator K.obj L.obj := by
  change GradedHomology.tensorator K.obj L.obj ≫
    (GradedHomology.homologyFunctor (V := V)).map (𝟙 (K.obj ⊗ L.obj)) = _
  rw [(GradedHomology.homologyFunctor (V := V)).map_id, Category.comp_id]

/-- The inverse tensor map of restricted homology is the explicitly constructed
zero-differential tensorator inverse. -/
theorem homologyFunctor_δ (K L : Complexes V c) :
    Functor.OplaxMonoidal.δ (homologyFunctor V c) K L =
      (tensoratorIso K.property L.property).inv := by
  apply (cancel_mono (Functor.LaxMonoidal.μ (homologyFunctor V c) K L)).mp
  rw [Functor.Monoidal.δ_μ, homologyFunctor_μ, ← tensoratorIso_hom, Iso.inv_hom_id]

/-- The inverse unit map of restricted homology is the inverse canonical
graded unit comparison. -/
theorem homologyFunctor_η :
    Functor.OplaxMonoidal.η (homologyFunctor V c) = (GradedHomology.unitIso (V := V)).inv := by
  apply (cancel_mono (Functor.LaxMonoidal.ε (homologyFunctor V c))).mp
  rw [Functor.Monoidal.η_ε, homologyFunctor_ε]
  exact (GradedHomology.unitIso (V := V)).inv_hom_id.symm

end HomologicalComplex.ZeroDifferential
