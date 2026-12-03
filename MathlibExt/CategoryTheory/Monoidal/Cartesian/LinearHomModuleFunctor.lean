/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModule
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleCarrierTransport
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Module-valued functoriality of internal linear Hom

For a commutative internal ring in a braided Cartesian category, fixed precomposition and
postcomposition on the native linear-Hom equalizers are linear maps for their pointwise modules.
They require only the closed source objects and the defining Hom equalizers involved. The fixed
congruence isomorphism likewise uses only its three Hom equalizers and two source triples.

With Cartesian closed structure and equalizers for all objects, these maps give a bifunctor
contravariant in its source and covariant in its target, additive in each variable. Its forgetful
image retains the native equalizer carriers and the original pre/postcomposition arrows.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C}

section Ring

variable [RingObj R]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. Precomposition by `f : M ⟶ N`
preserves pointwise addition of complete linear families: `(f₁ + f₂) ∘ f = f₁ ∘ f + f₂ ∘ f` for all
`f₁ f₂ : A ⟶ linearHom N P`. -/
lemma linearHomAdd_precomp {M N : ModuleObjCat R} (f : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)]
    {A : C}
    (f₁ f₂ : A ⟶ linearHom N P) :
    (lift f₁ f₂ ≫ linearHomAdd N P) ≫ precomp f P =
      lift (f₁ ≫ precomp f P) (f₂ ≫ precomp f P) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomAdd_pair_value, evaluationPoints_precomp]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. Postcomposition by `f : N ⟶ P` preserves pointwise addition of complete linear
families: `f ∘ (f₁ + f₂) = f ∘ f₁ + f ∘ f₂` for all `f₁ f₂ : A ⟶ linearHom M N`. -/
lemma linearHomAdd_postcomp (M : ModuleObjCat R) {N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)]
    {A : C}
    (f₁ f₂ : A ⟶ linearHom M N) :
    (lift f₁ f₂ ≫ linearHomAdd M N) ≫ postcomp f =
      lift (f₁ ≫ postcomp f) (f₂ ≫ postcomp f) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomAdd_pair_value, evaluationPoints_postcomp,
    AddMonObj.add_comp]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`, `HasEqualizer
(lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. Precomposition by a sum of
linear maps is the pointwise sum of the two precompositions: `precomp (f + g) P = lift (precomp f P)
(precomp g P) ≫ linearHomAdd M P`. -/
lemma precomp_add {M N : ModuleObjCat R} (f g : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    precomp (f + g) P = lift (precomp f P) (precomp g P) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomAdd_pair_value, evaluationPoints_precomp,
    hom_add, AddMonObj.comp_add, evaluationPoints_add]

/-- In a braided Cartesian category with an internal ring `R`, assume `Closed M.X`, `Closed (M.X ⊗
M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M P)
(lawRhs M P)`. Postcomposition by a sum of linear maps is the pointwise sum of the two
postcompositions: `postcomp (f + g) = lift (postcomp f) (postcomp g) ≫ linearHomAdd M P`. -/
lemma postcomp_add (M : ModuleObjCat R) {N P : ModuleObjCat R} (f g : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    postcomp (M := M) (f + g) = lift (postcomp f) (postcomp g) ≫ linearHomAdd M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomAdd_pair_value, evaluationPoints_postcomp,
    hom_add, AddMonObj.comp_add]

end Ring

variable [CommRingObj R]

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`,
`HasEqualizer (lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. Precomposition
by `f : M ⟶ N` commutes with the pointwise action: `(c • φ) ∘ f = c • (φ ∘ f)` for every scalar `c :
A ⟶ R` and family `φ : A ⟶ linearHom N P`. -/
lemma linearHomSMul_precomp {M N : ModuleObjCat R} (f : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)]
    {A : C}
    (c : A ⟶ R) (φ : A ⟶ linearHom N P) :
    (lift c φ ≫ linearHomSMul N P) ≫ precomp f P =
      lift c (φ ≫ precomp f P) ≫ linearHomSMul M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomSMul_pair_value, evaluationPoints_precomp]

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer
(lawLhs M P) (lawRhs M P)`. Postcomposition by `f : N ⟶ P` commutes with the pointwise action: `f ∘
(c • φ) = c • (f ∘ φ)` for every scalar `c : A ⟶ R` and family `φ : A ⟶ linearHom M N`. -/
lemma linearHomSMul_postcomp (M : ModuleObjCat R) {N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)]
    {A : C}
    (c : A ⟶ R) (φ : A ⟶ linearHom M N) :
    (lift c φ ≫ linearHomSMul M N) ≫ postcomp f =
      lift c (φ ≫ postcomp f) ≫ linearHomSMul M P := by
  apply evaluationPoints_ext M P
  intro T q v
  simp only [← Category.assoc, comp_lift, linearHomSMul_pair_value, evaluationPoints_postcomp,
    IsModHom.map_smul]

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`,
`HasEqualizer (lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. Precomposition
by `f : M ⟶ N` is an internal linear map `linearHomModule N P ⟶ linearHomModule M P`. Its carrier is
the original equalizer arrow `precomp f P`, so evaluation sends `v,d` to evaluation of `v ≫
f.hom,d`. -/
def linearHomModulePrecomp {M N : ModuleObjCat R} (f : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHomModule N P ⟶ linearHomModule M P :=
  Hom.ofPointLaws (M := linearHomModule N P) (N := linearHomModule M P) (precomp f P)
    (fun x y ↦ linearHomAdd_precomp f P x y) (fun c x ↦ linearHomSMul_precomp f P c x)

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer
(lawLhs M P) (lawRhs M P)`. Postcomposition by `f : N ⟶ P` is an internal linear map
`linearHomModule M N ⟶ linearHomModule M P`. Its carrier is the original equalizer arrow `postcomp
f`, so evaluation sends `v,d` to `evaluationPoints M N v d ≫ f.hom`. -/
def linearHomModulePostcomp (M : ModuleObjCat R) {N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHomModule M N ⟶ linearHomModule M P :=
  Hom.ofPointLaws (M := linearHomModule M N) (N := linearHomModule M P) (postcomp f)
    (fun x y ↦ linearHomAdd_postcomp M f x y) (fun c x ↦ linearHomSMul_postcomp M f c x)

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`,
`HasEqualizer (lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. The carrier of
the module-valued source change is exactly `precomp f P`. -/
@[simp]
lemma linearHomModulePrecomp_hom {M N : ModuleObjCat R} (f : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    (linearHomModulePrecomp f P).hom = precomp f P := rfl

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer
(lawLhs M P) (lawRhs M P)`. The carrier of the module-valued target change is exactly `postcomp
f`. -/
@[simp]
lemma linearHomModulePostcomp_hom (M : ModuleObjCat R) {N P : ModuleObjCat R} (f : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    (linearHomModulePostcomp M f).hom = postcomp f := rfl

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed N.X`, `Closed (N.X ⊗ N.X)`, `Closed (R ⊗ N.X)`,
`HasEqualizer (lawLhs N P) (lawRhs N P)`, `HasEqualizer (lawLhs M P) (lawRhs M P)`. Source change is
additive in the changing morphism: precomposition by `f + g` is the sum of precomposition by `f` and
by `g` between the pointwise modules. -/
lemma linearHomModulePrecomp_add {M N : ModuleObjCat R} (f g : M ⟶ N) (P : ModuleObjCat R)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed N.X] [Closed (N.X ⊗ N.X)]
    [Closed (R ⊗ N.X)] [HasEqualizer (lawLhs N P) (lawRhs N P)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHomModulePrecomp (f + g) P =
      linearHomModulePrecomp f P + linearHomModulePrecomp g P :=
  hom_ext (precomp_add f g P)

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer
(lawLhs M P) (lawRhs M P)`. Target change is additive in the changing morphism: postcomposition by
`f + g` is the sum of postcomposition by `f` and by `g` between the pointwise modules. -/
lemma linearHomModulePostcomp_add (M : ModuleObjCat R) {N P : ModuleObjCat R} (f g : N ⟶ P)
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M P) (lawRhs M P)] :
    linearHomModulePostcomp M (f + g) =
      linearHomModulePostcomp M f + linearHomModulePostcomp M g :=
  hom_ext (postcomp_add M f g)

section Functor

variable [MonoidalClosed C] [HasEqualizers C]

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
module-valued internal Hom is a bifunctor `(ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R ⥤ ModuleObjCat R`.
Its value at `M,N` is `linearHomModule M.unop N`, its covariant maps are `linearHomModulePostcomp`,
and its contravariant components are `linearHomModulePrecomp`. Both identity and composition laws
and the interchange/naturality square hold. -/
def linearHomModuleFunctor : (ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R ⥤ ModuleObjCat R where
  obj M :=
    { obj N := linearHomModule M.unop N
      map f := linearHomModulePostcomp M.unop f
      map_id N := hom_ext (postcomp_id M.unop N)
      map_comp f g := hom_ext (postcomp_comp f g) }
  map f :=
    { app N := linearHomModulePrecomp f.unop N
      naturality := by
        intro X Y g
        apply hom_ext
        exact (precomp_postcomp f.unop g).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    apply hom_ext
    exact precomp_id M.unop N
  map_comp f g := by
    apply NatTrans.ext
    funext N
    apply hom_ext
    exact precomp_comp g.unop f.unop

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
module-valued Hom bifunctor sends `M,N` to `linearHomModule M.unop N`. -/
@[simp]
lemma linearHomModuleFunctor_obj_obj (M : (ModuleObjCat R)ᵒᵖ) (N : ModuleObjCat R) :
    (linearHomModuleFunctor.obj M).obj N = linearHomModule M.unop N := rfl

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
module-valued Hom bifunctor sends a target map `g` to `linearHomModulePostcomp M.unop g`. -/
@[simp]
lemma linearHomModuleFunctor_obj_map (M : (ModuleObjCat R)ᵒᵖ) {N P : ModuleObjCat R}
    (g : N ⟶ P) : (linearHomModuleFunctor.obj M).map g = linearHomModulePostcomp M.unop g := rfl

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
component of the module-valued Hom bifunctor at a source map `f` and target `N` is
`linearHomModulePrecomp f.unop N`. -/
@[simp]
lemma linearHomModuleFunctor_map_app {M M' : (ModuleObjCat R)ᵒᵖ} (f : M ⟶ M')
    (N : ModuleObjCat R) : (linearHomModuleFunctor.map f).app N = linearHomModulePrecomp f.unop N :=
  rfl


/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
covariant internal-Hom functor at each fixed source module preserves sums of linear maps. -/
instance linearHomModuleFunctor_obj_additive (M : (ModuleObjCat R)ᵒᵖ) :
    (linearHomModuleFunctor.obj M).Additive where
  map_add {_ _ f g} := linearHomModulePostcomp_add M.unop f g

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
contravariant internal-Hom functor at each fixed target module preserves sums of linear maps in the
opposite module category. -/
instance linearHomModuleFunctor_flip_obj_additive (N : ModuleObjCat R) :
    (linearHomModuleFunctor.flip.obj N).Additive where
  map_add {_ _ f g} := linearHomModulePrecomp_add f.unop g.unop N

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
forgetting the module-valued Hom at a fixed source gives the original ambient Hom functor. The
natural isomorphism has identity carrier arrows in both directions at every target. -/
def linearHomModuleFunctorObjForgetIso (M : ModuleObjCat R) :
    linearHomModuleFunctor.obj (Opposite.op M) ⋙ forget R ≅
      linearHomFunctor.obj (Opposite.op M) :=
  NatIso.ofComponents (fun N ↦ Iso.refl (linearHom M N)) (by
    intro N P f
    change postcomp f ≫ 𝟙 _ = 𝟙 _ ≫ postcomp f
    simp)

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
forgetting the module-valued Hom at a fixed target gives the original contravariant ambient Hom
functor. The natural isomorphism has identity carrier arrows in both directions at every source. -/
def linearHomModuleFunctorFlipObjForgetIso (N : ModuleObjCat R) :
    linearHomModuleFunctor.flip.obj N ⋙ forget R ≅ linearHomFunctor.flip.obj N :=
  NatIso.ofComponents (fun M ↦ Iso.refl (linearHom M.unop N)) (by
    intro M P f
    change precomp f.unop N ≫ 𝟙 _ = 𝟙 _ ≫ precomp f.unop N
    simp)

end Functor

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗
M'.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`,
`HasEqualizer (lawLhs M' N') (lawRhs M' N')`. Simultaneous isomorphisms `e : M ≅ M'`, `d : N ≅ N'`
give an isomorphism between the pointwise Hom modules. Its forward carrier is `precomp e.inv N ≫
postcomp d.hom` and its inverse carrier is `postcomp d.inv ≫ precomp e.hom N`, the two directions of
`linearHomCongrIso e d`. -/
def linearHomModuleCongrIso {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    linearHomModule M N ≅ linearHomModule M' N' :=
  isoOfCarrier (M := linearHomModule M N) (N := linearHomModule M' N') (linearHomCongrIso e d)
    (linear := (linearHomModulePrecomp e.inv N ≫ linearHomModulePostcomp M' d.hom).isModuleObjHom)

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗
M'.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`,
`HasEqualizer (lawLhs M' N') (lawRhs M' N')`. The forward carrier of `linearHomModuleCongrIso e d`
is `precomp e.inv N ≫ postcomp d.hom`. -/
@[simp]
lemma linearHomModuleCongrIso_hom_hom {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomModuleCongrIso e d).hom.hom = precomp e.inv N ≫ postcomp d.hom := rfl

/-- In a braided Cartesian category with a commutative internal ring `R`, assume `Closed M.X`,
`Closed (M.X ⊗ M.X)`, `Closed (R ⊗ M.X)`, `Closed M'.X`, `Closed (M'.X ⊗ M'.X)`, `Closed (R ⊗
M'.X)`, `HasEqualizer (lawLhs M N) (lawRhs M N)`, `HasEqualizer (lawLhs M' N) (lawRhs M' N)`,
`HasEqualizer (lawLhs M' N') (lawRhs M' N')`. The inverse carrier of `linearHomModuleCongrIso e d`
is `postcomp d.inv ≫ precomp e.hom N`. -/
@[simp]
lemma linearHomModuleCongrIso_inv_hom {M M' N N' : ModuleObjCat R} (e : M ≅ M') (d : N ≅ N')
    [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)] [Closed M'.X] [Closed (M'.X ⊗ M'.X)]
    [Closed (R ⊗ M'.X)] [HasEqualizer (lawLhs M N) (lawRhs M N)]
    [HasEqualizer (lawLhs M' N) (lawRhs M' N)] [HasEqualizer (lawLhs M' N') (lawRhs M' N')] :
    (linearHomModuleCongrIso e d).inv.hom = postcomp d.inv ≫ precomp e.hom N := rfl

end CategoryTheory.ModuleObjCat
