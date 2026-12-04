/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme
public import MathlibExt.AlgebraicGeometry.SmallEtaleSubcanonical
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# The constant sheaf on the small étale site

Let `X` be a scheme and `M` a type. On the small étale site of `X`:

* `AlgebraicGeometry.Scheme.Etale.locallyConstantSheaf`: the presheaf `U ↦ LocallyConstant U M` of
  locally constant `M`-valued functions is a sheaf. Through main's
  `AlgebraicGeometry.Scheme.constantHomEquiv`, it is the functor of points `U ↦ Hom_X(U, ∐_M X)`
  of the constant `X`-scheme on `M` (`AlgebraicGeometry.Scheme.Etale.locallyConstantPresheafIso`),
  which is a sheaf because the small étale site is subcanonical. Unlike
  `AlgebraicGeometry.Scheme.locallyConstantPresheaf` in `ConstantGroupScheme`, a presheaf of
  groups on the category of all `X`-schemes (with no topology, for a multiplicative group), this is
  the presheaf of locally constant functions on the small étale site, for any type `M`; on objects,
  when `M` is a group, it is that presheaf composed with `Etale.forget X` and the forgetful functor.
* `AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstant`: **the constant sheaf on `M` is
  the sheaf of locally constant functions**. The canonical map from the constant presheaf, sending
  a value to its constant function, is locally injective (an empty `U` is covered by the empty
  family) and locally surjective (a locally constant function is constant on the clopen pieces
  where it takes each value), hence becomes an isomorphism after sheafification.
* `AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule`: the same for sheaves of
  `R`-modules in universe `u + 1`, where an `R`-module `M` gives the sheaf
  `AlgebraicGeometry.Scheme.Etale.locallyConstantModuleSheaf`. For `X : Scheme.{0}` and
  `R = ULift ℤ`, these are sheaves in main's étale coefficient category `Coefficients X`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}}

-- An étale `X`-scheme with empty underlying space is covered by every sieve.
lemma mem_smallEtaleTopology_of_isEmpty (U : X.Etale) [IsEmpty U.left] (S : Sieve U) :
    S ∈ X.smallEtaleTopology U := by
  refine X.smallEtaleTopology.superset_covering ?_
    ((ofArrows_mem_smallEtaleTopology_iff (W := U) (Z := fun i : PEmpty.{u + 1} ↦ i.elim)
      (fun i ↦ i.elim)).mpr ?_)
  · rintro V g ⟨W, a, b, ⟨i⟩, -⟩
    exact i.elim
  · ext x
    exact isEmptyElim x

-- The clopen piece of `U` where a locally constant function takes the value `m`
-- (`Scheme.locallyConstantFiber`), as an étale `X`-scheme.
noncomputable def fiberObj {M : Type u} (U : X.Etale) (s : LocallyConstant U.left M) (m : M) :
    X.Etale :=
  Etale.mk ((Scheme.locallyConstantFiber (T := U.toComma) s m).ι ≫ U.hom)

-- Its inclusion into `U`.
noncomputable def fiberHom {M : Type u} (U : X.Etale) (s : LocallyConstant U.left M) (m : M) :
    fiberObj U s m ⟶ U :=
  MorphismProperty.Over.homMk (Scheme.locallyConstantFiber (T := U.toComma) s m).ι

-- The inclusion is the open immersion of the piece.
lemma fiberHom_left {M : Type u} (U : X.Etale) (s : LocallyConstant U.left M) (m : M) :
    (fiberHom U s m).left = (Scheme.locallyConstantFiber (T := U.toComma) s m).ι :=
  rfl

-- The clopen pieces cover `U`.
lemma ofArrows_fiberHom_mem {M : Type u} (U : X.Etale) (s : LocallyConstant U.left M) :
    Sieve.ofArrows _ (fiberHom U s) ∈ X.smallEtaleTopology U := by
  rw [ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨s x, ?_⟩
  exact (Scheme.Opens.range_ι
    (Scheme.locallyConstantFiber (T := U.toComma) s (s x))).symm.subset
      (Set.mem_singleton (s x))

-- On its piece, the function is constant.
lemma comap_fiberHom {M : Type u} (U : X.Etale) (s : LocallyConstant U.left M) (m : M) :
    s.comap ⟨(fiberHom U s m).left, (fiberHom U s m).left.continuous⟩ =
      LocallyConstant.const _ m := by
  ext y
  have : (fiberHom U s m).left y ∈
      Scheme.locallyConstantFiber (T := U.toComma) s m :=
    (Scheme.Opens.range_ι (Scheme.locallyConstantFiber (T := U.toComma) s m)).subset
      ⟨y, rfl⟩
  exact this

section Types

variable (X) (M : Type u)

/-- The presheaf `U ↦ LocallyConstant U M` of locally constant `M`-valued functions on the small
étale site of `X`, with restriction by composition. Unlike
`AlgebraicGeometry.Scheme.locallyConstantPresheaf` in `ConstantGroupScheme`, a presheaf of groups on
the category of all `X`-schemes (with no topology, for a multiplicative group), it lives on the
small étale site and takes any type `M`; on objects, when `M` is a group, it is that presheaf
composed with `Etale.forget X` and the forgetful functor. -/
@[simps]
def locallyConstantPresheaf : X.Etaleᵒᵖ ⥤ Type u where
  obj U := LocallyConstant U.unop.left M
  map f := ↾fun s ↦ s.comap ⟨f.unop.left, f.unop.left.continuous⟩
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

-- Main's `constantHomEquiv` is natural in the source.
lemma constantHomEquiv_symm_comap {T T' : Over X} (g : T ⟶ T') (t : LocallyConstant T'.left M) :
    (constantHomEquiv X M T).symm (t.comap ⟨g.left, g.left.continuous⟩) =
      g ≫ (constantHomEquiv X M T').symm t := by
  apply (constantHomEquiv X M T).injective
  ext x
  rw [Equiv.apply_symm_apply, constantHomEquiv_apply, Over.comp_left, Scheme.Hom.comp_apply,
    ← constantHomEquiv_apply, Equiv.apply_symm_apply]
  rfl

/-- The presheaf of locally constant `M`-valued functions is the functor of points
`U ↦ Hom_X(U, ∐_M X)` of the constant `X`-scheme on `M`, through main's `constantHomEquiv`. -/
noncomputable def locallyConstantPresheafIso :
    locallyConstantPresheaf X M ≅ (Etale.forget X).op ⋙ yoneda.obj (constant X M) :=
  NatIso.ofComponents (fun U ↦ (constantHomEquiv X M ((Etale.forget X).obj U.unop)).symm.toIso)
    (fun {U V} f ↦ by
      ext s
      exact constantHomEquiv_symm_comap X M ((Etale.forget X).map f.unop) s)

-- The presheaf of locally constant functions is a sheaf, being representable.
lemma isSheaf_locallyConstantPresheaf :
    Presheaf.IsSheaf X.smallEtaleTopology (locallyConstantPresheaf X M) :=
  (Presheaf.isSheaf_of_iso_iff (locallyConstantPresheafIso X M)).mpr (isSheaf_overHom X _)

/-- The sheaf `U ↦ LocallyConstant U M` on the small étale site of `X`. -/
def locallyConstantSheaf : Sheaf X.smallEtaleTopology (Type u) :=
  ⟨locallyConstantPresheaf X M, isSheaf_locallyConstantPresheaf X M⟩

/-- The canonical map from the constant presheaf on `M` to the locally constant functions, sending a
value `m` to the constant function `m`. -/
def constToLocallyConstant : (Functor.const X.Etaleᵒᵖ).obj M ⟶ locallyConstantPresheaf X M where
  app U := ↾fun m ↦ LocallyConstant.const _ m

-- The map is locally injective (not objectwise: all constants agree on an empty `U`).
instance : Presheaf.IsLocallyInjective X.smallEtaleTopology (constToLocallyConstant X M) where
  equalizerSieve_mem {U} m m' h := by
    rcases isEmpty_or_nonempty U.unop.left with hU | ⟨⟨x⟩⟩
    · exact mem_smallEtaleTopology_of_isEmpty _ _
    · have hm : m = m' := LocallyConstant.congr_fun h x
      subst hm
      convert X.smallEtaleTopology.top_mem U.unop
      ext V f
      simp

-- The map is locally surjective.
instance : Presheaf.IsLocallySurjective X.smallEtaleTopology (constToLocallyConstant X M) where
  imageSieve_mem {U} s := by
    refine X.smallEtaleTopology.superset_covering ?_ (ofArrows_fiberHom_mem U s)
    rintro V f ⟨W, a, b, ⟨m⟩, rfl⟩
    refine ⟨m, LocallyConstant.ext fun y ↦ ?_⟩
    exact (congr_arg (fun t ↦ t ((a.left) y)) (comap_fiberHom U s m)).symm

/-- **The constant sheaf on the small étale site is the sheaf of locally constant functions**:
the sheafification of the constant presheaf on `M` is `U ↦ LocallyConstant U M`. -/
noncomputable def constantSheafIsoLocallyConstant :
    (constantSheaf X.smallEtaleTopology (Type u)).obj M ≅ locallyConstantSheaf X M :=
  haveI : IsIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map
      (constToLocallyConstant X M)) :=
    (GrothendieckTopology.W_iff _ _).mp (GrothendieckTopology.W_of_isLocallyBijective _ _)
  asIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map (constToLocallyConstant X M)) ≪≫
    (sheafificationIso (locallyConstantSheaf X M)).symm

end Types

section Module

variable (X) (R : Type (u + 1)) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The presheaf of `R`-modules `U ↦ LocallyConstant U M` on the small étale site of `X`, lifted
to universe `u + 1`, the universe of main's étale coefficients. -/
@[simps]
def locallyConstantModulePresheaf : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R where
  obj U := ModuleCat.of R (ULift.{u + 1} (LocallyConstant U.unop.left M))
  map f := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    LocallyConstant.comapₗ R ⟨f.unop.left, f.unop.left.continuous⟩ ∘ₗ
      ULift.moduleEquiv.toLinearMap)
  map_id _ := by
    ext s x
    rfl
  map_comp _ _ := by
    ext s x
    rfl

-- Its underlying presheaf of types is the lifted presheaf of locally constant functions.
lemma isSheaf_locallyConstantModulePresheaf :
    Presheaf.IsSheaf X.smallEtaleTopology (locallyConstantModulePresheaf X R M) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget (ModuleCat.{u + 1} R))]
  exact (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) :
      locallyConstantPresheaf X M ⋙ uliftFunctor.{u + 1} ≅ _)).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (isSheaf_locallyConstantPresheaf X M))

/-- The sheaf of `R`-modules `U ↦ LocallyConstant U M` on the small étale site of `X`. -/
def locallyConstantModuleSheaf : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R) :=
  ⟨locallyConstantModulePresheaf X R M, isSheaf_locallyConstantModulePresheaf X R M⟩

/-- The canonical map from the constant presheaf of `R`-modules on `M` to the locally constant
functions, sending a value `m` to the constant function `m`. -/
def constToLocallyConstantModule :
    (Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of R (ULift.{u + 1} M)) ⟶
      locallyConstantModulePresheaf X R M where
  app U := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ LocallyConstant.constₗ R ∘ₗ
    ULift.moduleEquiv.toLinearMap)

-- The map is locally injective (not objectwise: all constants agree on an empty `U`).
instance :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (constToLocallyConstantModule X R M) where
  equalizerSieve_mem {U} m m' h := by
    rcases isEmpty_or_nonempty U.unop.left with hU | ⟨⟨x⟩⟩
    · exact mem_smallEtaleTopology_of_isEmpty _ _
    · have hm : m = m' := ULift.ext (LocallyConstant.congr_fun (congr_arg ULift.down h) x)
      subst hm
      convert X.smallEtaleTopology.top_mem U.unop
      ext V f
      simp

-- The map is locally surjective.
instance :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (constToLocallyConstantModule X R M) where
  imageSieve_mem {U} s := by
    refine X.smallEtaleTopology.superset_covering ?_ (ofArrows_fiberHom_mem U s.down)
    rintro V f ⟨W, a, b, ⟨m⟩, rfl⟩
    refine ⟨ULift.up m, ULift.ext (LocallyConstant.ext fun y ↦ ?_)⟩
    exact (congr_arg (fun t ↦ t ((a.left) y)) (comap_fiberHom U s.down m)).symm

/-- **The constant sheaf of `R`-modules on the small étale site is the sheaf of locally constant
functions**: the sheafification of the constant presheaf on `M` (lifted to universe `u + 1`) is
`U ↦ LocallyConstant U M`. For `X : Scheme.{0}` and `R = ULift ℤ` these are sheaves in main's
`Coefficients X`. -/
noncomputable def constantSheafIsoLocallyConstantModule :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).obj
        (ModuleCat.of R (ULift.{u + 1} M)) ≅ locallyConstantModuleSheaf X R M :=
  haveI : IsIso ((presheafToSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).map
      (constToLocallyConstantModule X R M)) :=
    (GrothendieckTopology.W_iff _ _).mp (GrothendieckTopology.W_of_isLocallyBijective _ _)
  asIso ((presheafToSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).map
      (constToLocallyConstantModule X R M)) ≪≫
    (sheafificationIso (locallyConstantModuleSheaf X R M)).symm

end Module

end AlgebraicGeometry.Scheme.Etale
