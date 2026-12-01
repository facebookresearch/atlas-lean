/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Constant group schemes

For a scheme `S` and a type `G`, the constant `S`-scheme on `G` is the coproduct
`∐_{γ ∈ G} S` over `S` (`AlgebraicGeometry.Scheme.constant`). For a group `G` it is a group object
in schemes over `S`, the **constant group scheme**:

* `AlgebraicGeometry.Scheme.constantHomEquiv`: morphisms `T ⟶ ∐_γ S` over `S` are the locally
  constant maps from `T` to `G`, through the component index
  `AlgebraicGeometry.Scheme.constantIndex`;
* `AlgebraicGeometry.Scheme.constantRepresentableBy` and the `GrpObj` instance: the constant scheme
  represents the presheaf of groups of locally constant `G`-valued functions
  (`AlgebraicGeometry.Scheme.locallyConstantPresheaf`), which gives its group law;
* `AlgebraicGeometry.Scheme.constantHomEquiv_mul`: the group law on points is pointwise
  multiplication;
* `AlgebraicGeometry.Scheme.constantHomEquivOfConnected`: over a connected nonempty `T`, the
  points are the elements of `G`;
* for a field `k` and finite `G`: `AlgebraicGeometry.Scheme.constantIsoSpec`, the constant scheme
  is `Spec (G → k)`, with `AlgebraicGeometry.Scheme.constant_hom_eq`; it is finite and étale over
  `k` (`AlgebraicGeometry.Scheme.isFinite_constant_hom`,
  `AlgebraicGeometry.Scheme.etale_constant_hom`), of order `dim_k (G → k) = |G|`
  (Mathlib's `Module.finrank_fintype_fun_eq_card`).

The inverse of `constantHomEquiv` writes `T` as the coproduct of the clopen pieces where a
locally constant function is constant (`AlgebraicGeometry.Scheme.locallyConstantDecomp`) and maps
the piece where it takes the value `γ` to the copy of `S` indexed by `γ`
(`AlgebraicGeometry.Scheme.toConstant`).

Reference: the Stacks project, Groupoid Schemes, Example 39.5.6 (Tag 03YW), for the constant group,
its functor of points and its group law.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (G : Type u)

/-- The constant `S`-scheme on a type `G`: the coproduct `∐_{γ ∈ G} S` over `S`. -/
noncomputable def constant : Over S :=
  Over.mk (Sigma.desc fun _ : G ↦ 𝟙 S)

/-- The component index `∐_{γ ∈ G} S → G` of a point of the constant scheme. -/
noncomputable def constantIndex : LocallyConstant (∐ fun _ : G ↦ S : Scheme) G where
  toFun x := ((sigmaMk fun _ : G ↦ S).symm x).1
  isLocallyConstant s := (sigmaMk fun _ : G ↦ S).symm.continuous.isOpen_preimage _
    (isOpen_sigma_fst_preimage s)

variable {S G}

@[simp]
lemma constantIndex_ι (γ : G) (x : S) :
    constantIndex S G (Sigma.ι (fun _ : G ↦ S) γ x) = γ := by
  change ((sigmaMk fun _ : G ↦ S).symm _).1 = γ
  rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma mem_range_ι_of_constantIndex {γ : G} {y : (∐ fun _ : G ↦ S : Scheme)}
    (hy : constantIndex S G y = γ) : y ∈ Set.range (Sigma.ι (fun _ : G ↦ S) γ) := by
  obtain ⟨⟨δ, p⟩, rfl⟩ := (sigmaMk fun _ : G ↦ S).surjective y
  rw [sigmaMk_mk] at hy ⊢
  rw [constantIndex_ι] at hy
  subst hy
  exact ⟨p, rfl⟩

section Glue

variable {T : Over S} (f : LocallyConstant T.left G)

/-- The clopen piece of `T` where `f` takes the value `γ`. -/
def locallyConstantFiber (γ : G) : T.left.Opens := ⟨f ⁻¹' {γ}, f.isLocallyConstant.isOpen_fiber γ⟩

/-- `T` as the coproduct of the pieces where `f` is constant. -/
noncomputable def locallyConstantDecomp :
    (∐ fun γ ↦ (locallyConstantFiber f γ : Scheme)) ⟶ T.left :=
  Sigma.desc fun γ ↦ (locallyConstantFiber f γ).ι

instance : IsIso (locallyConstantDecomp f) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨isOpenImmersion_sigmaDesc _ _ ?_, Surjective.sigmaDesc_of_union_range_eq_univ ?_⟩
  · intro γ δ h
    simp only [Function.onFun, Scheme.Opens.range_ι]
    rw [Set.disjoint_left]
    intro x hx hx'
    exact h ((hx : f x = γ).symm.trans hx')
  · simp only [Scheme.Opens.range_ι]
    rw [Set.eq_univ_iff_forall]
    intro x
    exact Set.mem_iUnion.mpr ⟨f x, rfl⟩

/-- The morphism `T → ∐_{γ ∈ G} S` sending the piece where `f = γ` to the copy indexed by `γ`. -/
noncomputable def toConstant : T.left ⟶ (∐ fun _ : G ↦ S) :=
  inv (locallyConstantDecomp f) ≫ Limits.Sigma.map fun γ ↦ (locallyConstantFiber f γ).ι ≫ T.hom

lemma ι_toConstant (γ : G) :
    (locallyConstantFiber f γ).ι ≫ toConstant f =
      ((locallyConstantFiber f γ).ι ≫ T.hom) ≫ Sigma.ι (fun _ : G ↦ S) γ := by
  have : (locallyConstantFiber f γ).ι = Sigma.ι _ γ ≫ locallyConstantDecomp f := by
    simp [locallyConstantDecomp]
  calc (locallyConstantFiber f γ).ι ≫ toConstant f
      = Sigma.ι _ γ ≫ locallyConstantDecomp f ≫ toConstant f := by rw [← Category.assoc, ← this]
    _ = _ := by rw [toConstant, IsIso.hom_inv_id_assoc, Limits.Sigma.ι_map]

lemma toConstant_desc : toConstant f ≫ Sigma.desc (fun _ : G ↦ 𝟙 S) = T.hom := by
  rw [← cancel_epi (locallyConstantDecomp f)]
  ext γ
  simp [locallyConstantDecomp, toConstant]

lemma constantIndex_toConstant (x : T.left) : constantIndex S G (toConstant f x) = f x := by
  have hx : x ∈ Set.range (locallyConstantFiber f (f x)).ι := by
    rw [Scheme.Opens.range_ι]; exact rfl
  obtain ⟨u, hu⟩ := hx
  have hu' : f ((locallyConstantFiber f (f x)).ι u) = f x := by rw [hu]
  rw [← hu, ← Scheme.Hom.comp_apply, ι_toConstant, Scheme.Hom.comp_apply, constantIndex_ι, hu']

end Glue

/-- A morphism `g : T ⟶ ∐_γ S` over `S` is determined by its component index: on an open `V` of
`T` mapping into the copy indexed by `γ`, it is the structure morphism followed by that copy. -/
lemma ι_eq_of_constantIndex {T : Over S} (g : T.left ⟶ (∐ fun _ : G ↦ S))
    (hg : g ≫ Sigma.desc (fun _ : G ↦ 𝟙 S) = T.hom) (γ : G) (V : T.left.Opens)
    (hV : ∀ x ∈ V, constantIndex S G (g x) = γ) :
    V.ι ≫ g = (V.ι ≫ T.hom) ≫ Sigma.ι (fun _ : G ↦ S) γ := by
  have hrange : Set.range (V.ι ≫ g) ⊆ Set.range (Sigma.ι (fun _ : G ↦ S) γ) := by
    rintro _ ⟨u, rfl⟩
    exact mem_range_ι_of_constantIndex (hV _ u.2)
  have hl := IsOpenImmersion.lift_fac _ _ hrange
  have : IsOpenImmersion.lift _ _ hrange = V.ι ≫ T.hom := by
    have h1 : IsOpenImmersion.lift _ _ hrange =
        IsOpenImmersion.lift _ _ hrange ≫ Sigma.ι (fun _ : G ↦ S) γ ≫
          Sigma.desc (fun _ : G ↦ 𝟙 S) := by simp
    rw [h1, ← Category.assoc, hl, Category.assoc, hg]
  rw [← hl, this]

lemma toConstant_comap {T : Over S} (g : T.left ⟶ (∐ fun _ : G ↦ S))
    (hg : g ≫ Sigma.desc (fun _ : G ↦ 𝟙 S) = T.hom) :
    toConstant ((constantIndex S G).comap ⟨g, g.continuous⟩) = g := by
  set f := (constantIndex S G).comap ⟨g, g.continuous⟩
  rw [← cancel_epi (locallyConstantDecomp f)]
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  simp only [locallyConstantDecomp, colimit.ι_desc_assoc, Discrete.functor_obj_eq_as,
    Cofan.mk_pt, Cofan.mk_ι_app]
  rw [ι_toConstant, ι_eq_of_constantIndex g hg γ]
  intro x hx
  exact hx

variable (S G) in
/-- The constant scheme represents locally constant `G`-valued functions: morphisms `T ⟶ ∐_γ S`
over `S` are the locally constant maps from `T` to `G`. -/
noncomputable def constantHomEquiv (T : Over S) :
    (T ⟶ constant S G) ≃ LocallyConstant T.left G where
  toFun g := (constantIndex S G).comap
    ⟨(g.left : T.left ⟶ (∐ fun _ : G ↦ S)), g.left.continuous⟩
  invFun f := Over.homMk (toConstant f) (toConstant_desc f)
  left_inv g := Over.OverMorphism.ext (toConstant_comap g.left (Over.w g))
  right_inv f := by
    ext x
    exact constantIndex_toConstant f x

@[simp]
lemma constantHomEquiv_apply {T : Over S} (g : T ⟶ constant S G) (x : T.left) :
    constantHomEquiv S G T g x = constantIndex S G (g.left x) := rfl

variable [Group G]

variable (S G) in
/-- The presheaf of groups of locally constant `G`-valued functions on `S`-schemes. -/
noncomputable def locallyConstantPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (LocallyConstant T.unop.left G)
  map h := GrpCat.ofHom (LocallyConstant.comapMonoidHom ⟨h.unop.left, h.unop.left.continuous⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S G) in
/-- The constant scheme represents `locallyConstantPresheaf S G`. -/
noncomputable def constantRepresentableBy :
    (locallyConstantPresheaf S G ⋙ CategoryTheory.forget GrpCat).RepresentableBy
      (constant S G) where
  homEquiv {T} := constantHomEquiv S G T
  homEquiv_comp _ _ := rfl

/-- **The constant group scheme** `∐_{γ ∈ G} S` over `S` on a group `G`, as a group object in
schemes over `S`: its group law is the one making its functor of points the group of locally
constant `G`-valued functions. -/
noncomputable instance : GrpObj (constant S G) :=
  GrpObj.ofRepresentableBy _ _ (constantRepresentableBy S G)

open scoped MonObj in
/-- Under `constantHomEquiv`, the product of morphisms into the constant group scheme is the
pointwise product of locally constant functions. -/
lemma constantHomEquiv_mul {T : Over S} (g h : T ⟶ constant S G) :
    constantHomEquiv S G T (g * h) = constantHomEquiv S G T g * constantHomEquiv S G T h := by
  let Φ := ((yonedaMonObjIsoOfRepresentableBy (constant S G)
    (locallyConstantPresheaf S G ⋙ forget₂ GrpCat MonCat) (constantRepresentableBy S G)).hom.app
      (Opposite.op T)).hom
  have hΦ (a : T ⟶ constant S G) : Φ a = constantHomEquiv S G T a :=
    yonedaMonObjIsoOfRepresentableBy_hom_app_hom_apply _ _ _ _ a
  rw [← hΦ, ← hΦ, ← hΦ]
  exact map_mul Φ g h

/-- Over a connected nonempty `S`-scheme `T`, the morphisms `T ⟶ ∐_γ S` over `S` are the elements
of `G`. -/
noncomputable def constantHomEquivOfConnected (T : Over S) [ConnectedSpace T.left] :
    (T ⟶ constant S G) ≃ G :=
  (constantHomEquiv S G T).trans
    { toFun f := f (Classical.arbitrary _)
      invFun γ := LocallyConstant.const _ γ
      left_inv f := by
        ext x
        exact (f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _)
      right_inv _ := rfl }

section Finite

variable (k : Type u) [Field k] (G : Type u)

/-- For a field `k` and a finite type `G`, the constant scheme `∐_{γ ∈ G} Spec k` is
`Spec (G → k)`. -/
noncomputable def constantIsoSpec [Finite G] :
    (constant (Spec (.of k)) G).left ≅ Spec (.of (G → k)) :=
  @asIso _ _ _ _ (sigmaSpec.{u, u} fun _ : G ↦ CommRingCat.of k)
    (instIsIsoSchemeSigmaSpecOfFinite.{u} fun _ : G ↦ CommRingCat.of k)

lemma constant_hom_eq [Finite G] :
    (constant (Spec (.of k)) G).hom =
      (constantIsoSpec k G).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (G → k))) := by
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  simp only [constant, Over.mk_hom, constantIsoSpec, asIso_hom, colimit.ι_desc, Cofan.mk_pt,
    Cofan.mk_ι_app]
  rw [← Category.assoc, ι_sigmaSpec.{u, u}, ← Spec.map_comp, ← Spec.map_id]
  rfl

/-- For finite `G`, the constant scheme over a field `k` is finite over `k`. -/
instance isFinite_constant_hom [Finite G] : IsFinite (constant (Spec (.of k)) G).hom := by
  rw [constant_hom_eq]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (G → k)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

/-- For finite `G`, the constant scheme over a field `k` is étale over `k`. -/
instance etale_constant_hom [Finite G] : Etale (constant (Spec (.of k)) G).hom := by
  rw [constant_hom_eq]
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap k (G → k)))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  infer_instance

end Finite

end AlgebraicGeometry.Scheme
