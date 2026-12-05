/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationDiagonalIso
public import MathlibExt.AlgebraicTopology.SimplicialSet.CGWHRealizationProduct

/-!
# The native coend comparison after geometric realization in CGWH

Use the original geometric-realization product isomorphism, with its actual two
projections. The resulting comparison on the geometric realizations of the native
standard-simplex coends has the expected maps on their original weighted injections.
This is a point-set comparison, independent of any lift to a homotopy category.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits Opposite MonoidalCategory

namespace SSet.RealizationDiagonalGenerators

local notation "F" => SSet.toCGWH
local notation "fst" => CartesianMonoidalCategory.fst
local notation "snd" => CartesianMonoidalCategory.snd

/-- Identify the native simplicial tensor with the categorical product of the same two objects. -/
abbrev nativeTensorProdIso (A B : SSet.{v}) : A ⊗ B ≅ A ⨯ B :=
  (CartesianMonoidalCategory.tensorLeftIsoProd A).app B

/-- The original CGWH product comparison with the native simplicial tensor as source. -/
def geometricTensorIso (A B : SSet.{v}) :
    SSet.toCGWH.{u, v}.obj (A ⊗ B) ≅ SSet.toCGWH.{u, v}.obj A ⨯ SSet.toCGWH.{u, v}.obj B :=
  (F).mapIso (nativeTensorProdIso A B) ≪≫ SSet.realizationProdIsoCGWH A B

@[reassoc]
theorem geometricTensorIso_hom_fst (A B : SSet.{v}) :
    (geometricTensorIso.{u, v} A B).hom ≫ Limits.prod.fst = (F).map (fst A B) := by
  rw [geometricTensorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    realizationProdIsoCGWH_hom_fst, ← Functor.map_comp]
  apply congrArg (fun k => SSet.toCGWH.{u, v}.map k)
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) (limit.isLimit _)
    ⟨WalkingPair.left⟩

@[reassoc]
theorem geometricTensorIso_hom_snd (A B : SSet.{v}) :
    (geometricTensorIso.{u, v} A B).hom ≫ Limits.prod.snd = (F).map (snd A B) := by
  rw [geometricTensorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    realizationProdIsoCGWH_hom_snd, ← Functor.map_comp]
  apply congrArg (fun k => SSet.toCGWH.{u, v}.map k)
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) (limit.isLimit _)
    ⟨WalkingPair.right⟩

/-- The original tensorator is natural in its two original inputs. -/
theorem geometricTensorIso_natural {A A' B B' : SSet.{v}} (f : A ⟶ A') (g : B ⟶ B') :
    SSet.toCGWH.{u, v}.map (f ⊗ₘ g) ≫ (geometricTensorIso.{u, v} A' B').hom =
      (geometricTensorIso.{u, v} A B).hom ≫ Limits.prod.map ((F).map f) ((F).map g) := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, geometricTensorIso_hom_fst, Limits.prod.map_fst,
      geometricTensorIso_hom_fst_assoc, ← Functor.map_comp, CartesianMonoidalCategory.tensorHom_fst]
  · simp only [Category.assoc, geometricTensorIso_hom_snd, Limits.prod.map_snd,
      geometricTensorIso_hom_snd_assoc, ← Functor.map_comp, CartesianMonoidalCategory.tensorHom_snd]

local notation "W" => SSet.stdSimplex
/-- The original native standard-simplex coend injection. -/
abbrev nativeInjection (X : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    (W).obj i ⊗ X.obj (op i) ⟶ realization.obj X :=
  coend.ι ((TensorCoend.diagram scalar.flip W).obj X) i

/-- The actual native coend injection, viewed from the product of the original CGWH weight
and the original CGWH coefficient. -/
def geometricGenerator (X : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    SSet.toCGWH.{u, v}.obj ((W).obj i) ⨯ (F).obj (X.obj (op i)) ⟶ (F).obj (realization.obj X) :=
  (geometricTensorIso.{u, v} ((W).obj i) (X.obj (op i))).inv ≫ (F).map (nativeInjection X i)

/-- The original coend relation still holds after replacing each tensor by its exact geometric
product comparison: a weight map can be moved to the contravariant coefficient. -/
theorem geometricGenerator_condition (X : SimplicialObject SSet.{v})
    {i j : SimplexCategory} (a : i ⟶ j) :
    Limits.prod.map (𝟙 (SSet.toCGWH.{u, v}.obj ((W).obj i))) ((F).map (X.map a.op)) ≫
        geometricGenerator X i =
      Limits.prod.map ((F).map ((W).map a)) (𝟙 ((F).obj (X.obj (op j)))) ≫
        geometricGenerator X j := by
  let e := geometricTensorIso.{u, v} ((W).obj i) (X.obj (op j))
  have hi := geometricTensorIso_natural.{u, v} (𝟙 ((W).obj i)) (X.map a.op)
  have hj := geometricTensorIso_natural.{u, v} ((W).map a) (𝟙 (X.obj (op j)))
  rw [(F).map_id, id_tensorHom] at hi
  rw [(F).map_id, tensorHom_id] at hj
  apply (cancel_epi e.hom).mp
  unfold geometricGenerator
  rw [← Category.assoc, ← hi, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← hj, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  exact congrArg (fun k => SSet.toCGWH.{u, v}.map k)
    (coend.condition ((TensorCoend.diagram scalar.flip W).obj X) a)

/-- The original native binary coend comparison followed by the original CGWH tensorator. -/
def geometricComparison (X Y : SimplicialObject SSet.{v}) :
    SSet.toCGWH.{u, v}.obj (realization.obj (X ⊗ Y)) ≅
      (F).obj (realization.obj X) ⨯ (F).obj (realization.obj Y) :=
  (F).mapIso (comparisonIso X Y) ≪≫ geometricTensorIso (realization.obj X) (realization.obj Y)

/-- The geometric comparison uses the original forward coend map, not a new product map. -/
theorem geometricComparison_hom (X Y : SimplicialObject SSet.{v}) :
    (geometricComparison.{u, v} X Y).hom = (F).map (comparison X Y) ≫
      (geometricTensorIso (realization.obj X) (realization.obj Y)).hom := by
  rw [comparison_eq_iso_hom]
  rfl

private theorem comparison_same_weight (X Y : SimplicialObject SSet.{v})
    {m i : SimplexCategory} (a : m ⟶ i) (x : (X.obj (op i)).obj (op m))
    (y : (Y.obj (op i)).obj (op m)) :
    (comparison X Y).app (op m) (generator (X ⊗ Y) a ⟨x, y⟩) =
      ⟨generator X a x, generator Y a y⟩ := by
  rw [generator_slide (X ⊗ Y) a]
  exact comparison_lifts_generator_pair X Y a a x y

private theorem nativeInjection_fst (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    nativeInjection (X ⊗ Y) i ≫ comparison X Y ≫ fst _ _ =
      ((W).obj i ◁ fst (X.obj (op i)) (Y.obj (op i))) ≫ nativeInjection X i := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, x, y⟩
  obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  change ((comparison X Y).app m (generator (X ⊗ Y) a ⟨x, y⟩)).1 = generator X a x
  rw [comparison_same_weight]

private theorem nativeInjection_snd (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    nativeInjection (X ⊗ Y) i ≫ comparison X Y ≫ snd _ _ =
      ((W).obj i ◁ snd (X.obj (op i)) (Y.obj (op i))) ≫ nativeInjection Y i := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, x, y⟩
  obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  change ((comparison X Y).app m (generator (X ⊗ Y) a ⟨x, y⟩)).2 = generator Y a y
  rw [comparison_same_weight]

/-- The first projection on an original CGWH weight-coefficient generator. -/
theorem geometricComparison_generator_fst (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    geometricGenerator (X ⊗ Y) i ≫ (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.fst =
      Limits.prod.map (𝟙 ((F).obj ((W).obj i)))
        ((F).map (fst (X.obj (op i)) (Y.obj (op i)))) ≫ geometricGenerator X i := by
  let e := geometricTensorIso.{u, v} ((W).obj i) ((X ⊗ Y).obj (op i))
  have h := geometricTensorIso_natural.{u, v} (𝟙 ((W).obj i))
    (fst (X.obj (op i)) (Y.obj (op i)))
  rw [(F).map_id, id_tensorHom] at h
  apply (cancel_epi e.hom).mp
  calc
    _ = (F).map (nativeInjection (X ⊗ Y) i) ≫ (F).map (comparison X Y) ≫
        (F).map (fst (realization.obj X) (realization.obj Y)) := by
      simp only [geometricGenerator, geometricComparison_hom, Category.assoc,
        geometricTensorIso_hom_fst, Iso.hom_inv_id_assoc, e]
    _ = (F).map (((W).obj i) ◁ fst (X.obj (op i)) (Y.obj (op i))) ≫
          (F).map (nativeInjection X i) := by
      simpa only [Functor.map_comp, Category.assoc] using congrArg
        (fun k => SSet.toCGWH.{u, v}.map k) (nativeInjection_fst X Y i)
    _ = _ := by
      have h' := congrArg
        (fun k => k ≫ (geometricTensorIso.{u, v} ((W).obj i) (X.obj (op i))).inv ≫
          (F).map (nativeInjection X i)) h
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
      simp only [geometricGenerator]
      exact h'

/-- The second projection on the very same original generator. -/
theorem geometricComparison_generator_snd (X Y : SimplicialObject SSet.{v}) (i : SimplexCategory) :
    geometricGenerator (X ⊗ Y) i ≫ (geometricComparison.{u, v} X Y).hom ≫ Limits.prod.snd =
      Limits.prod.map (𝟙 ((F).obj ((W).obj i)))
        ((F).map (snd (X.obj (op i)) (Y.obj (op i)))) ≫ geometricGenerator Y i := by
  let e := geometricTensorIso.{u, v} ((W).obj i) ((X ⊗ Y).obj (op i))
  have h := geometricTensorIso_natural.{u, v} (𝟙 ((W).obj i))
    (snd (X.obj (op i)) (Y.obj (op i)))
  rw [(F).map_id, id_tensorHom] at h
  apply (cancel_epi e.hom).mp
  calc
    _ = (F).map (nativeInjection (X ⊗ Y) i) ≫ (F).map (comparison X Y) ≫
        (F).map (snd (realization.obj X) (realization.obj Y)) := by
      simp only [geometricGenerator, geometricComparison_hom, Category.assoc,
        geometricTensorIso_hom_snd, Iso.hom_inv_id_assoc, e]
    _ = (F).map (((W).obj i) ◁ snd (X.obj (op i)) (Y.obj (op i))) ≫
          (F).map (nativeInjection Y i) := by
      simpa only [Functor.map_comp, Category.assoc] using congrArg
        (fun k => SSet.toCGWH.{u, v}.map k) (nativeInjection_snd X Y i)
    _ = _ := by
      have h' := congrArg
        (fun k => k ≫ (geometricTensorIso.{u, v} ((W).obj i) (Y.obj (op i))).inv ≫
          (F).map (nativeInjection Y i)) h
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
      simp only [geometricGenerator]
      exact h'

end SSet.RealizationDiagonalGenerators
