/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationDiagonalGenerators
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# The native standard-simplex coend is diagonal evaluation

This is the co-Yoneda calculation for bisimplicial sets. It sends a generator `(u, x)` to
its coefficient restricted along `u` in the external diagram degree. Its inverse uses the
identity weight. The coend relation, rather than an assumed product comparison, proves
that the two maps are inverse.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory

namespace SSet.RealizationDiagonalGenerators

/-- The actual restriction of a bisimplicial set along the native diagonal. -/
def diagonal (X : SimplicialObject SSet.{w}) : SSet.{w} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj X

/-- Restrict the coefficient of a generator by its weight map. -/
def generatorToDiagonal (X : SimplicialObject SSet.{w}) (i : SimplexCategory) :
    stdSimplex.obj i ⊗ X.obj (op i) ⟶ diagonal X where
  app m := ↾fun x => (X.map (stdSimplex.objEquiv.{w} x.1).op).app m x.2
  naturality m n k := by
    ext ⟨s, x⟩
    obtain ⟨u, rfl⟩ := stdSimplex.objEquiv.{w}.symm.surjective s
    change (X.map (stdSimplex.objEquiv.{w}
      ((stdSimplex.obj i).map k (stdSimplex.objEquiv.{w}.symm u))).op).app n
        ((X.obj (op i)).map k x) =
      (X.obj n).map k ((X.map k).app m ((X.map (stdSimplex.objEquiv.{w}
        (stdSimplex.objEquiv.{w}.symm u)).op).app m x))
    rw [stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hop : (k.unop ≫ u).op = u.op ≫ k := rfl
    rw [hop, X.map_comp, NatTrans.comp_app]
    change (X.map k).app n ((X.map u.op).app n ((X.obj (op i)).map k x)) =
      (X.obj n).map k ((X.map k).app m ((X.map u.op).app m x))
    exact (congrArg (fun z => (X.map k).app n z) (NatTrans.naturality_apply (X.map u.op) k x)).trans
      (NatTrans.naturality_apply (X.map k) k ((X.map u.op).app m x))

/-- On the generator with weight `u`, the diagonal map is the external coefficient restriction. -/
theorem generatorToDiagonal_app (X : SimplicialObject SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : (X.obj (op i)).obj (op m)) :
    (generatorToDiagonal X i).app (op m) ⟨stdSimplex.objEquiv.{w}.symm u, x⟩ =
      (X.map u.op).app (op m) x := by
  change (X.map (stdSimplex.objEquiv.{w} (stdSimplex.objEquiv.{w}.symm u)).op).app (op m) x = _
  rw [Equiv.apply_symm_apply]

local notation "Gen" => TensorCoend.diagram (Functor.flip scalar) stdSimplex

/-- The generator maps satisfy the original weight/diagram coend relation. -/
def toDiagonal (X : SimplicialObject SSet.{w}) : realization.obj X ⟶ diagonal X :=
  coend.desc (F := (Gen).obj X) (generatorToDiagonal X) (by
    intro i j f
    ext m ⟨s, x⟩
    obtain ⟨u, rfl⟩ := stdSimplex.objEquiv.{w}.symm.surjective s
    change (generatorToDiagonal X i).app m
        ⟨stdSimplex.objEquiv.{w}.symm u, (X.map f.op).app m x⟩ =
      (generatorToDiagonal X j).app m
        ⟨(stdSimplex.map f).app m (stdSimplex.objEquiv.{w}.symm u), x⟩
    rw [← stdSimplex.objEquiv_symm_comp]
    change (X.map (stdSimplex.objEquiv.{w} (stdSimplex.objEquiv.{w}.symm u)).op).app m
        ((X.map f.op).app m x) =
      (X.map (stdSimplex.objEquiv.{w} (stdSimplex.objEquiv.{w}.symm (u ≫ f))).op).app m x
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hop : (u ≫ f).op = f.op ≫ u.op := rfl
    rw [hop, X.map_comp, NatTrans.comp_app]
    rfl)

/-- The coend homomorphism recovers each specified generator map. -/
@[reassoc]
theorem ι_toDiagonal (X : SimplicialObject SSet.{w}) (i : SimplexCategory) :
    coend.ι ((Gen).obj X) i ≫ toDiagonal X = generatorToDiagonal X i := by
  unfold toDiagonal
  rw [coend.ι_desc]

/-- The comparison to the diagonal on an actual coend element. -/
theorem toDiagonal_generator (X : SimplicialObject SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : (X.obj (op i)).obj (op m)) :
    (toDiagonal X).app (op m) (generator X u x) = (X.map u.op).app (op m) x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (ι_toDiagonal X i) (op m))
    ⟨stdSimplex.objEquiv.{w}.symm u, x⟩).trans (generatorToDiagonal_app X u x)

/-- The native simplicial operator acts on both the weight and the coefficient. -/
theorem generator_map (X : SimplicialObject SSet.{w}) {m n : SimplexCategoryᵒᵖ}
    {i : SimplexCategory} (u : m.unop ⟶ i) (x : (X.obj (op i)).obj m) (k : m ⟶ n) :
    (realization.obj X).map k (generator X u x) =
      generator X (k.unop ≫ u) ((X.obj (op i)).map k x) := by
  let ι := coend.ι ((Gen).obj X) i
  have h := NatTrans.naturality_apply ι k
    (⟨stdSimplex.objEquiv.{w}.symm u, x⟩ : (((Gen).obj X).obj (op i)).obj i |>.obj m)
  change ι.app n ⟨(stdSimplex.obj i).map k (stdSimplex.objEquiv.{w}.symm u),
      (X.obj (op i)).map k x⟩ = (realization.obj X).map k (generator X u x) at h
  rw [stdSimplex.map_objEquiv_symm] at h
  exact h.symm

/-- The inverse diagonal map uses the identity weight at each simplex. -/
def fromDiagonal (X : SimplicialObject SSet.{w}) : diagonal X ⟶ realization.obj X where
  app m := ↾fun x => generator X (𝟙 m.unop) x
  naturality m n k := by
    ext x
    change generator X (𝟙 n.unop) ((X.obj n).map k ((X.map k).app m x)) =
      (realization.obj X).map k (generator X (𝟙 m.unop) x)
    rw [generator_map, Category.comp_id, generator_slide X k.unop ((X.obj m).map k x)]
    exact congrArg (generator X (𝟙 n.unop)) (NatTrans.naturality_apply (X.map k) k x).symm

/-- The actual standard-simplex realization coend is isomorphic to diagonal evaluation. -/
def diagonalIso (X : SimplicialObject SSet.{w}) : realization.obj X ≅ diagonal X where
  hom := toDiagonal X
  inv := fromDiagonal X
  hom_inv_id := by
    apply coend.hom_ext
    intro i
    rw [ι_toDiagonal_assoc]
    change generatorToDiagonal X i ≫ fromDiagonal X =
      coend.ι ((Gen).obj X) i ≫ 𝟙 (coend ((Gen).obj X))
    rw [Category.comp_id]
    ext m ⟨s, x⟩
    obtain ⟨u, rfl⟩ := stdSimplex.objEquiv.{w}.symm.surjective s
    change generator X (𝟙 m.unop)
        ((generatorToDiagonal X i).app m ⟨stdSimplex.objEquiv.{w}.symm u, x⟩) =
      generator X u x
    rw [generatorToDiagonal_app, generator_slide X u x]
  inv_hom_id := by
    ext m x
    change (toDiagonal X).app m (generator X (𝟙 m.unop) x) = x
    rw [toDiagonal_generator]
    have hi : (𝟙 m.unop).op = 𝟙 m := rfl
    rw [hi, X.map_id, NatTrans.id_app]
    rfl

/-- Diagonal evaluation commutes with the native pointwise tensor of two bisimplicial sets. -/
def diagonalTensorIso (X Y : SimplicialObject SSet.{w}) :
    diagonal (X ⊗ Y) ≅ diagonal X ⊗ diagonal Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro m n k
    change ((X.map k).app m ⊗ₘ (Y.map k).app m) ≫
        ((X.obj n).map k ⊗ₘ (Y.obj n).map k) ≫ 𝟙 _ =
      𝟙 _ ≫ (((X.map k).app m ≫ (X.obj n).map k) ⊗ₘ
        ((Y.map k).app m ≫ (Y.obj n).map k))
    simp only [Category.comp_id, Category.id_comp, tensorHom_comp_tensorHom])

/-- The native binary realization isomorphism via diagonal evaluation. -/
def comparisonIso (X Y : SimplicialObject SSet.{w}) :
    realization.obj (X ⊗ Y) ≅ realization.obj X ⊗ realization.obj Y :=
  diagonalIso (X ⊗ Y) ≪≫ diagonalTensorIso X Y ≪≫
    ((diagonalIso X).symm ⊗ᵢ (diagonalIso Y).symm)

/-- The forward map is exactly the previously constructed coend comparison. -/
theorem comparison_eq_iso_hom (X Y : SimplicialObject SSet.{w}) :
    comparison X Y = (comparisonIso X Y).hom := by
  apply (cancel_epi (diagonalIso (X ⊗ Y)).inv).mp
  simp only [comparisonIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  exact comparison_identity_generator X Y m.unop x y

/-- The inverse of the checked binary comparison on arbitrary original generator pairs. -/
theorem inverse_generator_pair (X Y : SimplicialObject SSet.{w})
    {m i j : SimplexCategory} (u : m ⟶ i) (v : m ⟶ j)
    (x : (X.obj (op i)).obj (op m)) (y : (Y.obj (op j)).obj (op m)) :
    (comparisonIso X Y).inv.app (op m) ⟨generator X u x, generator Y v y⟩ =
      generator (X ⊗ Y) (𝟙 m) ⟨(X.map u.op).app (op m) x, (Y.map v.op).app (op m) y⟩ := by
  let z := generator (X ⊗ Y) (𝟙 m) ⟨(X.map u.op).app (op m) x, (Y.map v.op).app (op m) y⟩
  have h := comparison_lifts_generator_pair X Y u v x y
  rw [comparison_eq_iso_hom] at h
  change (comparisonIso X Y).hom.app (op m) z = _ at h
  rw [← h]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (comparisonIso X Y).hom_inv_id (op m)) z

end SSet.RealizationDiagonalGenerators
