/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialSpec

/-!
# Restriction of the sheaf of relative Kähler differentials to opens and affine opens

Let `f : X ⟶ Spec R` be a scheme over a ring `R`, and let `Ω_{X/R}` be
`AlgebraicGeometry.Scheme.Hom.kaehler f`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.kaehlerRestrictIso f j`: for an open immersion `j : Y ⟶ X`, an
  isomorphism of `𝒪_Y`-modules `f.kaehler.restrict j ≅ (j ≫ f).kaehler` (Stacks Project,
  Tag 01US), with its effect on universal differentials (`kaehlerRestrictIso_hom_d`,
  `kaehlerRestrictIso_inv_d`), and the variant `kaehlerPullbackIso` for
  `Scheme.Modules.pullback`.
* `AlgebraicGeometry.Scheme.Hom.kaehlerIsoOfIso f e`: the special case of an isomorphism of
  schemes `e : Y ≅ X`.
* `AlgebraicGeometry.Scheme.Hom.kaehlerAffineOpenEquiv f hU`: for an affine open `U`, a
  `Γ(X, U)`-linear isomorphism `Γ(Ω_{X/R}, U) ≃ Ω[Γ(X, U)⁄R]` sending `d s` to `d s`
  (`kaehlerAffineOpenEquiv_d`); Stacks Project, Tag 01UT, for an affine open of `X` over the
  base ring `R`.

Auxiliary results: the canonical morphism `kaehlerToPushforward f j : Ω_{X/R} ⟶ j_* Ω_{Y/R}` for
any morphism `j : Y ⟶ X`, `kaehlerCongr` for equal morphisms to `Spec R`, and
`IsAffineOpen.fromSpec_comp_eq_Spec_map`, which identifies `hU.fromSpec ≫ f` with `Spec.map` of
the ring map `R ⟶ Γ(X, U)`.

## Method

The comparison maps are built from the universal property of `Ω_{X/R}` (`kaehlerHomEquiv`) and
the adjunction `Scheme.Modules.restrictAdjunction` (`restrict j ⊣ pushforward j`): the derivation
`𝒪_Y → j^* Ω_{X/R}`, `s ↦ d ((j^♯)⁻¹ s)`, gives `Ω_{Y/R} ⟶ j^* Ω_{X/R}`; the derivation
`𝒪_X → j_* Ω_{Y/R}`, `s ↦ d (j^♯ s)`, gives `j^* Ω_{X/R} ⟶ Ω_{Y/R}` by adjunction. Both
composites are checked to be identities on universal differentials. The affine statement
combines the restriction along `hU.fromSpec : Spec Γ(X, U) ⟶ X` with `kaehlerSpecΓIso`.

The base is the constant ring `R` throughout.
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace PresheafOfModulesOfCommRing

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- For `j : Y ⟶ X`, the base map of `j ≫ f` at `j⁻¹(U)` is the base map of `f` at `U`
followed by `j^♯`. -/
lemma constToPresheaf_comp_app (j : Y ⟶ X) (U : X.Opens) :
    (j ≫ f).constToPresheaf.app (op (j ⁻¹ᵁ U)) = f.constToPresheaf.app (op U) ≫ j.app U := by
  simp only [constToPresheaf, Category.assoc, app_eq_appLE, appLE_comp_appLE]

variable (j : Y ⟶ X)

/-- For any morphism of schemes `j : Y ⟶ X`, the derivation `𝒪_X → j_* Ω_{Y/R}`,
`s ↦ d (j^♯ s)`, vanishing on `R`. -/
noncomputable def kaehlerDerivationPushforward :
    ((Modules.pushforward j).obj (j ≫ f).kaehler).presheafOfModulesOfCommRing.Derivation'
      f.constToPresheaf where
  d {U} := ((j ≫ f).kaehlerDerivation.d (X := op (j ⁻¹ᵁ U.unop))).comp
    (j.app U.unop).hom.toAddMonoidHom
  d_mul {U} a b := by
    change (j ≫ f).kaehlerDerivation.d (j.app U.unop (a * b)) =
      j.app U.unop a • (j ≫ f).kaehlerDerivation.d (j.app U.unop b) +
      j.app U.unop b • (j ≫ f).kaehlerDerivation.d (j.app U.unop a)
    rw [map_mul]
    exact Derivation.d_mul _ _ _
  d_map {U V} i x := by
    change (j ≫ f).kaehlerDerivation.d (j.app V.unop (X.presheaf.map i x)) =
      (j ≫ f).kaehler.presheafOfModulesOfCommRing.map ((Opens.map j.base).map i.unop).op
        ((j ≫ f).kaehlerDerivation.d (j.app U.unop x))
    rw [← Derivation.d_map]
    congr 1
    exact congr($(j.naturality i) x)
  d_app {U} r := by
    change (j ≫ f).kaehlerDerivation.d (j.app U.unop (f.constToPresheaf.app U r)) = 0
    have : j.app U.unop (f.constToPresheaf.app U r) =
        (j ≫ f).constToPresheaf.app (op (j ⁻¹ᵁ U.unop)) r := by
      rw [constToPresheaf_comp_app]
      rfl
    rw [this]
    exact Derivation'.d_app _ _

/-- For a morphism of schemes `j : Y ⟶ X`, the canonical morphism `Ω_{X/R} ⟶ j_* Ω_{Y/R}` of
`𝒪_X`-modules, sending `d s` to `d (j^♯ s)`. -/
noncomputable def kaehlerToPushforward :
    f.kaehler ⟶ (Modules.pushforward j).obj (j ≫ f).kaehler :=
  (f.kaehlerHomEquiv _).symm (f.kaehlerDerivationPushforward j)

/-- `kaehlerToPushforward f j` sends `d s` to `d (j^♯ s)`. -/
lemma kaehlerToPushforward_d {U : X.Opens} (s : Γ(X, U)) :
    (f.kaehlerToPushforward j).val.app (op U) (f.kaehlerDerivation.d (X := op U) s) =
      (j ≫ f).kaehlerDerivation.d (X := op (j ⁻¹ᵁ U)) (j.app U s) := by
  rw [kaehlerToPushforward, kaehlerHomEquiv_symm_d]
  rfl

section OpenImmersion

variable [IsOpenImmersion j]

/-- For an open immersion `j : Y ⟶ X`, the base map of `j ≫ f` at `V` is the base map of `f` at
`j(V)` followed by `j^♯ : 𝒪_X(j(V)) ≅ 𝒪_Y(V)`. -/
lemma constToPresheaf_comp_app_eq_appIso (V : Y.Opens) :
    (j ≫ f).constToPresheaf.app (op V) =
      f.constToPresheaf.app (op (j ''ᵁ V)) ≫ (j.appIso V).hom := by
  simp only [constToPresheaf, Category.assoc, appIso_hom', appLE_comp_appLE]

/-- For an open immersion `j : Y ⟶ X`, the derivation `𝒪_Y → j^* Ω_{X/R}` vanishing on `R`,
given on `V` by `s ↦ d ((j^♯)⁻¹ s)` with `(j^♯)⁻¹ : 𝒪_Y(V) ≅ 𝒪_X(j(V))`. -/
noncomputable def kaehlerDerivationRestrict :
    (f.kaehler.restrict j).presheafOfModulesOfCommRing.Derivation' (j ≫ f).constToPresheaf where
  d {V} := (f.kaehlerDerivation.d (X := op (j ''ᵁ V.unop))).comp
    (j.appIso V.unop).inv.hom.toAddMonoidHom
  d_mul {V} a b := by
    change f.kaehlerDerivation.d ((j.appIso V.unop).inv (a * b)) =
      (j.appIso V.unop).inv a • f.kaehlerDerivation.d ((j.appIso V.unop).inv b) +
      (j.appIso V.unop).inv b • f.kaehlerDerivation.d ((j.appIso V.unop).inv a)
    rw [map_mul]
    exact Derivation.d_mul _ _ _
  d_map {V W} i x := by
    change f.kaehlerDerivation.d ((j.appIso W.unop).inv (Y.presheaf.map i x)) =
      f.kaehler.presheafOfModulesOfCommRing.map (j.opensFunctor.map i.unop).op
        (f.kaehlerDerivation.d ((j.appIso V.unop).inv x))
    rw [← Derivation.d_map]
    congr 1
    exact congr($(j.appIso_inv_naturality i) x)
  d_app {V} r := by
    change f.kaehlerDerivation.d ((j.appIso V.unop).inv ((j ≫ f).constToPresheaf.app V r)) = 0
    rw [constToPresheaf_comp_app_eq_appIso, CommRingCat.comp_apply, Iso.hom_inv_id_apply]
    exact Derivation'.d_app f.kaehlerDerivation (X := op (j ''ᵁ V.unop)) r

/-- (Implementation) For an open immersion `j : Y ⟶ X`, the map from `(j ≫ f).kaehler` to
`f.kaehler.restrict j` induced, through the universal property of `(j ≫ f).kaehler`, by
`kaehlerDerivationRestrict f j`. -/
noncomputable def kaehlerRestrictInv : (j ≫ f).kaehler ⟶ f.kaehler.restrict j :=
  ((j ≫ f).kaehlerHomEquiv _).symm (f.kaehlerDerivationRestrict j)

-- `kaehlerRestrictInv f j` sends `d x` to `d ((j^♯)⁻¹ x)`.
lemma kaehlerRestrictInv_d {V : Y.Opens} (x : Γ(Y, V)) :
    (f.kaehlerRestrictInv j).val.app (op V) ((j ≫ f).kaehlerDerivation.d (X := op V) x) =
      f.kaehlerDerivation.d (X := op (j ''ᵁ V)) ((j.appIso V).inv x) := by
  rw [kaehlerRestrictInv, kaehlerHomEquiv_symm_d]
  rfl

/-- (Implementation) For an open immersion `j : Y ⟶ X`, the map from `f.kaehler.restrict j` to
`(j ≫ f).kaehler` adjoint to `kaehlerToPushforward f j` (under `Modules.restrictAdjunction j`). -/
noncomputable def kaehlerRestrictHom : f.kaehler.restrict j ⟶ (j ≫ f).kaehler :=
  ((Modules.restrictAdjunction j).homEquiv _ _).symm (f.kaehlerToPushforward j)

/-- `kaehlerRestrictHom f j` on sections over `V`, through the counit of `restrictAdjunction`. -/
lemma kaehlerRestrictHom_apply {V : Y.Opens} (y : Γ(f.kaehler.restrict j, V)) :
    (f.kaehlerRestrictHom j).val.app (op V) y =
      (j ≫ f).kaehler.presheaf.map (eqToHom (j.preimage_image_eq V).symm).op
        ((f.kaehlerToPushforward j).val.app (op (j ''ᵁ V)) y) := by
  rw [kaehlerRestrictHom, Adjunction.homEquiv_counit]
  rfl

/-- `kaehlerRestrictHom f j` is a left inverse of `kaehlerRestrictInv f j`. -/
lemma kaehlerRestrictInv_kaehlerRestrictHom :
    f.kaehlerRestrictInv j ≫ f.kaehlerRestrictHom j = 𝟙 _ := by
  apply kaehler_hom_ext
  intro V x
  change (f.kaehlerRestrictHom j).val.app (op V) ((f.kaehlerRestrictInv j).val.app (op V) _) = _
  rw [kaehlerRestrictInv_d]
  refine (f.kaehlerRestrictHom_apply j _).trans ?_
  erw [kaehlerToPushforward_d]
  change _ = (j ≫ f).kaehlerDerivation.d (X := op V) x
  have key : Y.presheaf.map (eqToHom (j.preimage_image_eq V).symm).op
      (j.app (j ''ᵁ V) ((j.appIso V).inv x)) = x := by
    rw [Scheme.Hom.appIso_inv_app_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    simp
  conv_rhs => rw [← key]
  exact ((j ≫ f).kaehlerDerivation.d_map (eqToHom (j.preimage_image_eq V).symm).op _).symm

/-- `kaehlerRestrictHom f j` is a right inverse of `kaehlerRestrictInv f j`. -/
lemma kaehlerRestrictHom_kaehlerRestrictInv :
    f.kaehlerRestrictHom j ≫ f.kaehlerRestrictInv j = 𝟙 _ := by
  apply ((Modules.restrictAdjunction j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  have h1 : (Modules.restrictAdjunction j).homEquiv _ _ (f.kaehlerRestrictHom j) =
      f.kaehlerToPushforward j := Equiv.apply_symm_apply _ _
  rw [h1, Adjunction.homEquiv_id]
  apply kaehler_hom_ext
  intro U s
  change (f.kaehlerRestrictInv j).val.app (op (j ⁻¹ᵁ U))
    ((f.kaehlerToPushforward j).val.app (op U) _) =
      f.kaehler.presheaf.map (homOfLE (j.image_preimage_le U)).op
        (f.kaehlerDerivation.d (X := op U) s)
  refine (congrArg _ (f.kaehlerToPushforward_d j s)).trans ?_
  have e : (j.appIso (j ⁻¹ᵁ U)).inv (j.app U s) =
      X.presheaf.map (homOfLE (j.image_preimage_le U)).op s := by
    rw [← CategoryTheory.comp_apply, Scheme.Hom.app_appIso_inv]
    rfl
  refine (f.kaehlerRestrictInv_d j _).trans ?_
  rw [e]
  exact f.kaehlerDerivation.d_map (homOfLE (j.image_preimage_le U)).op s

/-- **Restriction of the sheaf of relative differentials to an open (Stacks Project, Tag 01US).**
For a scheme `X` over a ring `R` (via `f : X ⟶ Spec R`) and an open immersion `j : Y ⟶ X`, the
restriction `j^* Ω_{X/R}` (`Scheme.Modules.restrict`) is isomorphic, as an `𝒪_Y`-module, to the
sheaf of relative differentials `(j ≫ f).kaehler` of `Y` over `R`. On sections over `V ⊆ Y` the
inverse sends `d s` to `d ((j^♯)⁻¹ s) ∈ Γ(Ω_{X/R}, j(V))` (`kaehlerRestrictIso_inv_d`). The base
is the constant ring `R` rather than a base scheme `S`. -/
noncomputable def kaehlerRestrictIso : f.kaehler.restrict j ≅ (j ≫ f).kaehler where
  hom := f.kaehlerRestrictHom j
  inv := f.kaehlerRestrictInv j
  hom_inv_id := f.kaehlerRestrictHom_kaehlerRestrictInv j
  inv_hom_id := f.kaehlerRestrictInv_kaehlerRestrictHom j

/-- The inverse of `kaehlerRestrictIso f j` sends `d x` (for `x ∈ Γ(Y, V)`) to
`d ((j^♯)⁻¹ x) ∈ Γ(Ω_{X/R}, j(V))`. -/
lemma kaehlerRestrictIso_inv_d {V : Y.Opens} (x : Γ(Y, V)) :
    (f.kaehlerRestrictIso j).inv.val.app (op V) ((j ≫ f).kaehlerDerivation.d (X := op V) x) =
      f.kaehlerDerivation.d (X := op (j ''ᵁ V)) ((j.appIso V).inv x) :=
  f.kaehlerRestrictInv_d j x

/-- The isomorphism `kaehlerRestrictIso f j` sends `d s` (for `s ∈ Γ(X, j(V))`) to
`d (j^♯ s) ∈ Γ(Ω_{Y/R}, V)`, where `j^♯ = (j.appIso V).hom`. -/
lemma kaehlerRestrictIso_hom_d {V : Y.Opens} (s : Γ(X, j ''ᵁ V)) :
    (f.kaehlerRestrictIso j).hom.val.app (op V) (f.kaehlerDerivation.d (X := op (j ''ᵁ V)) s) =
      (j ≫ f).kaehlerDerivation.d (X := op V) ((j.appIso V).hom s) := by
  have h := f.kaehlerRestrictIso_inv_d j ((j.appIso V).hom s)
  rw [Iso.hom_inv_id_apply] at h
  rw [← h]
  exact congr($((f.kaehlerRestrictIso j).inv_hom_id).val.app (op V) _)

/-- **Inverse image of `Ω_{X/R}` along an open immersion (Stacks Project, Tag 01US).** For an
open immersion `j : Y ⟶ X`, the inverse image `j^* Ω_{X/R}` (`Scheme.Modules.pullback`) is
isomorphic to `Ω_{Y/R} = (j ≫ f).kaehler`. -/
noncomputable def kaehlerPullbackIso :
    (Modules.pullback j).obj f.kaehler ≅ (j ≫ f).kaehler :=
  ((Modules.restrictFunctorIsoPullback j).app _).symm ≪≫ f.kaehlerRestrictIso j

end OpenImmersion

/-- **Invariance of `Ω_{X/R}` under isomorphisms of schemes.** For an isomorphism of schemes
`e : Y ≅ X`, the sheaf of relative differentials `(e.hom ≫ f).kaehler` of `Y` over `R` is
isomorphic to the restriction of `Ω_{X/R}` along `e.hom`. This is the special case of
`kaehlerRestrictIso` for the open immersion `e.hom`. -/
noncomputable def kaehlerIsoOfIso (e : Y ≅ X) : (e.hom ≫ f).kaehler ≅ f.kaehler.restrict e.hom :=
  (f.kaehlerRestrictIso e.hom).symm

section Congr

variable {f} {f' : X ⟶ Spec (CommRingCat.of R)}

/-- (Implementation) The universal derivation of `f'.kaehler`, viewed as a derivation vanishing
on `R` via `f` when `f = f'`. -/
noncomputable def kaehlerDerivationOfEq (h : f = f') :
    f'.kaehler.presheafOfModulesOfCommRing.Derivation' f.constToPresheaf where
  d := f'.kaehlerDerivation.d
  d_mul := f'.kaehlerDerivation.d_mul
  d_map := f'.kaehlerDerivation.d_map
  d_app {U} r := by
    subst h
    exact f.kaehlerDerivation.d_app r

/-- (Implementation) The morphism `f.kaehler ⟶ f'.kaehler` for `f = f'` induced by
`kaehlerDerivationOfEq`. -/
noncomputable def kaehlerCongrHom (h : f = f') : f.kaehler ⟶ f'.kaehler :=
  (f.kaehlerHomEquiv _).symm (kaehlerDerivationOfEq h)

-- `kaehlerCongrHom h` sends `d s` to `d s`.
lemma kaehlerCongrHom_d (h : f = f') {U : X.Opens} (s : Γ(X, U)) :
    (kaehlerCongrHom h).val.app (op U) (f.kaehlerDerivation.d (X := op U) s) =
      f'.kaehlerDerivation.d (X := op U) s := by
  rw [kaehlerCongrHom, kaehlerHomEquiv_symm_d]
  rfl

/-- The isomorphism `f.kaehler ≅ f'.kaehler` for equal morphisms `f = f'`, defined through the
universal property; it sends `d s` to `d s` (`kaehlerCongr_hom_d`). -/
noncomputable def kaehlerCongr (h : f = f') : f.kaehler ≅ f'.kaehler where
  hom := kaehlerCongrHom h
  inv := kaehlerCongrHom h.symm
  hom_inv_id := by
    apply kaehler_hom_ext
    intro U s
    change (kaehlerCongrHom h.symm).val.app (op U) ((kaehlerCongrHom h).val.app (op U) _) = _
    rw [kaehlerCongrHom_d, kaehlerCongrHom_d]
    rfl
  inv_hom_id := by
    apply kaehler_hom_ext
    intro U s
    change (kaehlerCongrHom h).val.app (op U) ((kaehlerCongrHom h.symm).val.app (op U) _) = _
    rw [kaehlerCongrHom_d, kaehlerCongrHom_d]
    rfl

/-- `kaehlerCongr h` sends `d s` to `d s`. -/
lemma kaehlerCongr_hom_d (h : f = f') {U : X.Opens} (s : Γ(X, U)) :
    (kaehlerCongr h).hom.val.app (op U) (f.kaehlerDerivation.d (X := op U) s) =
      f'.kaehlerDerivation.d (X := op U) s :=
  kaehlerCongrHom_d h s

/-- `(kaehlerCongr h).inv` sends `d s` to `d s`. -/
lemma kaehlerCongr_inv_d (h : f = f') {U : X.Opens} (s : Γ(X, U)) :
    (kaehlerCongr h).inv.val.app (op U) (f'.kaehlerDerivation.d (X := op U) s) =
      f.kaehlerDerivation.d (X := op U) s :=
  kaehlerCongrHom_d h.symm s

end Congr

end Hom

section SpecTop

variable {R : Type u} [CommRing R] {A : CommRingCat.{u}} (g : CommRingCat.of R ⟶ A)

/-- (Implementation) `kaehlerSpecΓIso` as an additive equivalence on the global sections
`Γ(Ω_{Spec A/R}, ⊤)`. -/
noncomputable def kaehlerSpecΓAddEquiv :
    Γ((Spec.map g).kaehler, ⊤) ≃+ CommRingCat.KaehlerDifferential g :=
  (kaehlerSpecΓIso g).toLinearEquiv.toAddEquiv

/-- `kaehlerSpecΓAddEquiv g` is `A`-linear, `A` acting on global sections via `ΓSpecIso`. -/
lemma kaehlerSpecΓAddEquiv_smul (a : A) (y : Γ((Spec.map g).kaehler, ⊤)) :
    kaehlerSpecΓAddEquiv g ((ΓSpecIso A).inv a • y) = a • kaehlerSpecΓAddEquiv g y :=
  (kaehlerSpecΓIso g).hom.hom.map_smul a y

-- `kaehlerSpecΓAddEquiv g` sends the universal derivation of `a ∈ A` to `d a`.
lemma kaehlerSpecΓAddEquiv_d (a : A) :
    kaehlerSpecΓAddEquiv g ((Spec.map g).kaehlerDerivation.d (X := op ⊤) ((ΓSpecIso A).inv a)) =
      CommRingCat.KaehlerDifferential.d (f := g) a :=
  kaehlerSpecΓIso_hom_d g a

end SpecTop

section Affine

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

/-- The ring map `Γ(X, ⊤) ⟶ Γ(Spec Γ(X, U), ⊤)` induced by `hU.fromSpec` is restriction to `U`
followed by `(ΓSpecIso Γ(X, U)).inv`. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.fromSpec_appTop :
    hU.fromSpec.appTop = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ (ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appTop, hU.fromSpec_app_of_le ⊤ le_top]
  conv_rhs => rw [← Category.comp_id (Scheme.ΓSpecIso Γ(X, U)).inv,
    ← CategoryTheory.Functor.map_id (Spec Γ(X, U)).presheaf (op ⊤)]
  rfl

/-- The image of `hU.fromSpec : Spec Γ(X, U) ⟶ X` is `U`. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.fromSpec_image_top : hU.fromSpec ''ᵁ ⊤ = U :=
  (hU.fromSpec.image_top_eq_opensRange).trans hU.opensRange_fromSpec

/-- After identifying `hU.fromSpec ''ᵁ ⊤` with `U`, the map on sections
`(hU.fromSpec.appIso ⊤).hom : Γ(X, U) ⟶ Γ(Spec Γ(X, U), ⊤)` is `(ΓSpecIso Γ(X, U)).inv`, the
inverse of `ΓSpecIso Γ(X, U) : Γ(Spec Γ(X, U), ⊤) ≅ Γ(X, U)`. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.fromSpec_appIso_top_hom (a : Γ(X, U)) :
    (hU.fromSpec.appIso ⊤).hom (X.presheaf.map (eqToHom hU.fromSpec_image_top).op a) =
      (ΓSpecIso Γ(X, U)).inv a := by
  rw [← CategoryTheory.comp_apply, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rw [Subsingleton.elim (_ ≫ _) (𝟙 (op (⊤ : (Spec Γ(X, U)).Opens))),
    CategoryTheory.Functor.map_id, Category.comp_id]

variable {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R))

/-- For an affine open `U` of a scheme `X` over `Spec R`, the composite
`hU.fromSpec ≫ f : Spec Γ(X, U) ⟶ Spec R` is `Spec.map` of the ring map
`f.constToPresheaf.app (op U) : R ⟶ Γ(X, U)`. -/
lemma _root_.AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_Spec_map :
    hU.fromSpec ≫ f = Spec.map (f.constToPresheaf.app (op U)) := by
  apply ext_of_isAffine
  have h : f.constToPresheaf.app (op U) ≫ (ΓSpecIso Γ(X, U)).inv =
      (ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map (f.constToPresheaf.app (op U))).appTop :=
    ΓSpecIso_inv_naturality _
  rw [← cancel_epi (ΓSpecIso (CommRingCat.of R)).inv, ← h, Hom.comp_appTop,
    hU.fromSpec_appTop]
  simp only [Hom.constToPresheaf, Hom.appLE, Category.assoc]
  rfl

namespace Hom

/-- (Implementation) The isomorphism of abelian groups
`Γ(Ω_{X/R}, U) ≅ Γ(Ω_{Spec Γ(X, U)/R}, ⊤)` obtained from `kaehlerRestrictIso` for
`hU.fromSpec`. -/
noncomputable def kaehlerAffineSectionsIso :
    Γ(f.kaehler, U) ≅ Γ((Spec.map (f.constToPresheaf.app (op U))).kaehler, ⊤) :=
  f.kaehler.presheaf.mapIso (eqToIso hU.fromSpec_image_top).op ≪≫
  (f.kaehler.restrictAppIso hU.fromSpec ⊤).symm ≪≫
  ((Modules.toPresheaf _).mapIso (f.kaehlerRestrictIso hU.fromSpec)).app (op ⊤) ≪≫
  ((Modules.toPresheaf _).mapIso (kaehlerCongr (hU.fromSpec_comp_eq_Spec_map f))).app (op ⊤)

/-- `kaehlerAffineSectionsIso f hU` as a composite of maps on sections. -/
lemma kaehlerAffineSectionsIso_hom_apply (x : Γ(f.kaehler, U)) :
    (f.kaehlerAffineSectionsIso hU).hom x =
      (kaehlerCongr (hU.fromSpec_comp_eq_Spec_map f)).hom.app ⊤
        ((f.kaehlerRestrictIso hU.fromSpec).hom.app ⊤
          ((f.kaehler.restrictAppIso hU.fromSpec ⊤).inv
            (f.kaehler.presheaf.map (eqToHom hU.fromSpec_image_top).op x))) := by
  rfl

/-- `kaehlerAffineSectionsIso f hU` sends `d s` to the universal derivation of the image of `s`
under `(ΓSpecIso Γ(X, U)).inv`, the inverse of `ΓSpecIso Γ(X, U) : Γ(Spec Γ(X, U), ⊤) ≅ Γ(X, U)`. -/
lemma kaehlerAffineSectionsIso_hom_d (s : Γ(X, U)) :
    (f.kaehlerAffineSectionsIso hU).hom (f.kaehlerDerivation.d (X := op U) s) =
      (Spec.map (f.constToPresheaf.app (op U))).kaehlerDerivation.d (X := op ⊤)
        ((ΓSpecIso Γ(X, U)).inv s) := by
  have h1 : f.kaehler.presheaf.map (eqToHom hU.fromSpec_image_top).op
      (f.kaehlerDerivation.d (X := op U) s) =
      f.kaehlerDerivation.d (X := op (hU.fromSpec ''ᵁ ⊤))
        (X.presheaf.map (eqToHom hU.fromSpec_image_top).op s) :=
    (f.kaehlerDerivation.d_map _ _).symm
  refine (f.kaehlerAffineSectionsIso_hom_apply hU _).trans ?_
  change (kaehlerCongr (hU.fromSpec_comp_eq_Spec_map f)).hom.val.app (op ⊤)
    ((f.kaehlerRestrictIso hU.fromSpec).hom.val.app (op ⊤)
      (f.kaehler.presheaf.map (eqToHom hU.fromSpec_image_top).op
        (f.kaehlerDerivation.d (X := op U) s))) = _
  rw [h1, kaehlerRestrictIso_hom_d, hU.fromSpec_appIso_top_hom, kaehlerCongr_hom_d]

/-- `kaehlerAffineSectionsIso f hU` is semilinear along `(ΓSpecIso Γ(X, U)).inv`. -/
lemma kaehlerAffineSectionsIso_hom_smul (a : Γ(X, U)) (x : Γ(f.kaehler, U)) :
    (f.kaehlerAffineSectionsIso hU).hom (a • x) =
      (ΓSpecIso Γ(X, U)).inv a • (f.kaehlerAffineSectionsIso hU).hom x := by
  rw [kaehlerAffineSectionsIso_hom_apply, kaehlerAffineSectionsIso_hom_apply, Modules.map_smul,
    Modules.smul_restrictAppIso_inv_apply, hU.fromSpec_appIso_top_hom, Modules.Hom.app_smul,
    Modules.Hom.app_smul]

/-- **Sections of `Ω_{X/R}` over an affine open (Stacks Project, Tag 01UT).** For a scheme `X`
over a ring `R` (via `f : X ⟶ Spec R`) and an affine open `U ⊆ X`, the `Γ(X, U)`-module
`Γ(Ω_{X/R}, U)` is isomorphic to the module of Kähler differentials `Ω[Γ(X, U)⁄R]`, where `R` acts
on `Γ(X, U)` through `f.constToPresheaf.app (op U)`. By `kaehlerAffineOpenEquiv_d` the
isomorphism sends the universal derivation `d s` of `s ∈ Γ(X, U)` to `d s`. It is obtained from
`kaehlerRestrictIso` for `hU.fromSpec : Spec Γ(X, U) ⟶ X` and the affine computation
`kaehlerSpecΓIso`. The base is the constant ring `R` rather than an affine open of a base scheme
`S`. -/
noncomputable def kaehlerAffineOpenEquiv :
    Γ(f.kaehler, U) ≃ₗ[Γ(X, U)] CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op U)) :=
  ((f.kaehlerAffineSectionsIso hU).addCommGroupIsoToAddEquiv.trans
    (kaehlerSpecΓAddEquiv (f.constToPresheaf.app (op U)))).toLinearEquiv (by
      intro a x
      change kaehlerSpecΓAddEquiv _ ((f.kaehlerAffineSectionsIso hU).hom (a • x)) =
        a • kaehlerSpecΓAddEquiv _ ((f.kaehlerAffineSectionsIso hU).hom x)
      rw [kaehlerAffineSectionsIso_hom_smul, kaehlerSpecΓAddEquiv_smul])

/-- The isomorphism `kaehlerAffineOpenEquiv f hU` sends the universal derivation
`d s ∈ Γ(Ω_{X/R}, U)` of `s ∈ Γ(X, U)` to `d s ∈ Ω[Γ(X, U)⁄R]` (Stacks Project, Tag 01UT). -/
lemma kaehlerAffineOpenEquiv_d (s : Γ(X, U)) :
    f.kaehlerAffineOpenEquiv hU (f.kaehlerDerivation.d (X := op U) s) =
      CommRingCat.KaehlerDifferential.d (f := f.constToPresheaf.app (op U)) s :=
  (congrArg (kaehlerSpecΓAddEquiv (f.constToPresheaf.app (op U)))
    (f.kaehlerAffineSectionsIso_hom_d hU s)).trans (kaehlerSpecΓAddEquiv_d _ s)

/-- The restriction of `Ω_{X/R}` along `hU.fromSpec : Spec Γ(X, U) ⟶ X`, for an affine open `U`,
is quasi-coherent. -/
theorem isQuasicoherent_kaehler_restrict_fromSpec :
    (f.kaehler.restrict hU.fromSpec).IsQuasicoherent :=
  -- It is isomorphic to `Ω[Γ(X, U)⁄R]^~` by `kaehlerRestrictIso` and `kaehlerSpecIso`.
  (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (f.kaehlerRestrictIso hU.fromSpec ≪≫ kaehlerCongr (hU.fromSpec_comp_eq_Spec_map f)).symm
    (inferInstance : (Spec.map (f.constToPresheaf.app (op U))).kaehler.IsQuasicoherent)

end Hom

end Affine

end AlgebraicGeometry.Scheme
