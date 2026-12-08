/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# Sheafification of a locally nonempty pseudo-torsor

Let `M` be a sheaf of `R`-modules on a site. A locally nonempty pseudo-torsor under `M`
(`CategoryTheory.PresheafPseudoTorsor`) is a presheaf of sets `Q` with an action of `M` that is
simply transitive on each nonempty `Q(U)`, and such that `Q` is locally nonempty. Its
sheafification is an `M`-torsor (`CategoryTheory.PresheafPseudoTorsor.sheafify`), for which the
sheafification map is equivariant (`CategoryTheory.PresheafPseudoTorsor.toSheafify_act`).

The action on `sheafify Q` extends that on `Q` uniquely, since sheafification inverts the locally
bijective map `Q × M ⟶ sheafify Q × M`. For the same reason the map of sheaves
`(s, m) ↦ (s, s · m)` is an isomorphism, so the action is simply transitive.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite Limits ConcreteCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]

/-- A **locally nonempty pseudo-torsor** under a sheaf of `R`-modules `M`: a presheaf of sets `Q`
with a right action `act U : Q(U) → M(U) → Q(U)` of `M`, natural in `U`, such that each map
`m ↦ act U q m` is a bijection `M(U) → Q(U)`, and such that `Q` is locally nonempty: for every
object `X`, the arrows `Y ⟶ X` with `Q(Y)` nonempty form a covering sieve. -/
structure PresheafPseudoTorsor (M : Sheaf J (ModuleCat.{max u v} R)) where
  /-- The underlying presheaf of sets. -/
  Q : Cᵒᵖ ⥤ Type (max u v)
  /-- The right action of `M` on `Q`. -/
  act : ∀ U : Cᵒᵖ, Q.obj U → M.obj.obj U → Q.obj U
  act_zero : ∀ (U : Cᵒᵖ) (q : Q.obj U), act U q 0 = q
  act_add : ∀ (U : Cᵒᵖ) (q : Q.obj U) (m m' : M.obj.obj U),
    act U q (m + m') = act U (act U q m) m'
  act_map : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (q : Q.obj U) (m : M.obj.obj U),
    Q.map f (act U q m) = act V (Q.map f q) ((M.obj.map f).hom m)
  bijective : ∀ (U : Cᵒᵖ) (q : Q.obj U), Function.Bijective (act U q)
  locallyNonempty : ∀ X : C, Presheaf.nonemptySieve Q X ∈ J X

namespace PresheafPseudoTorsor

section LocallyBijective

variable {F₁ F₂ H₁ H₂ : Cᵒᵖ ⥤ Type (max u v)} (φ : F₁ ⟶ F₂) (ψ : H₁ ⟶ H₂)

-- The product of two locally injective maps of presheaves of sets is locally injective.
lemma prodLift_isLocallyInjective [Presheaf.IsLocallyInjective J φ]
    [Presheaf.IsLocallyInjective J ψ] :
    Presheaf.IsLocallyInjective J (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ φ)
      (FunctorToTypes.prod.snd ≫ ψ)) where
  equalizerSieve_mem {X} x y h := by
    have h' : (φ.app X x.1, ψ.app X x.2) = (φ.app X y.1, ψ.app X y.2) := h
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.equalizerSieve_mem J φ x.1 y.1 (_root_.Prod.mk.inj h').1)
      (Presheaf.equalizerSieve_mem J ψ x.2 y.2 (_root_.Prod.mk.inj h').2))
    rintro Y g ⟨hg₁, hg₂⟩
    exact _root_.Prod.ext hg₁ hg₂

-- The product of two locally surjective maps of presheaves of sets is locally surjective.
lemma prodLift_isLocallySurjective [Presheaf.IsLocallySurjective J φ]
    [Presheaf.IsLocallySurjective J ψ] :
    Presheaf.IsLocallySurjective J (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ φ)
      (FunctorToTypes.prod.snd ≫ ψ)) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.imageSieve_mem J φ s.1) (Presheaf.imageSieve_mem J ψ s.2))
    rintro V g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), _root_.Prod.ext ha hb⟩

-- A product of two locally bijective maps of presheaves of sets is inverted by sheafification.
lemma W_prodLift [Presheaf.IsLocallyInjective J φ] [Presheaf.IsLocallyInjective J ψ]
    [Presheaf.IsLocallySurjective J φ] [Presheaf.IsLocallySurjective J ψ] :
    J.W (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ φ) (FunctorToTypes.prod.snd ≫ ψ)) :=
  (J.W_iff_isLocallyBijective _).2
    ⟨prodLift_isLocallyInjective φ ψ, prodLift_isLocallySurjective φ ψ⟩

-- The product of two sheaves of sets is a sheaf.
lemma isSheaf_prod {F G : Cᵒᵖ ⥤ Type (max u v)} (hF : Presheaf.IsSheaf J F)
    (hG : Presheaf.IsSheaf J G) : Presheaf.IsSheaf J (FunctorToTypes.prod F G) := by
  let A : Sheaf J (Type (max u v)) := ⟨F, hF⟩
  let B : Sheaf J (Type (max u v)) := ⟨G, hG⟩
  exact (Presheaf.isSheaf_of_iso_iff (PreservesLimitPair.iso (sheafToPresheaf J _) A B ≪≫
    FunctorToTypes.binaryProductIso F G)).1 (A ⨯ B).property

end LocallyBijective

variable {M : Sheaf J (ModuleCat.{max u v} R)} (T : PresheafPseudoTorsor M)

-- The sheafification of `Q` is a sheaf.
lemma isSheaf_sheafify : Presheaf.IsSheaf J (sheafify J T.Q) :=
  ((presheafToSheaf J (Type (max u v))).obj T.Q).property

variable (M) in
/-- The presheaf of sets underlying `M`. -/
abbrev forgetPresheaf : Cᵒᵖ ⥤ Type (max u v) :=
  M.obj ⋙ forget (ModuleCat.{max u v} R)

/-- The action of `M` on `Q`, as a map of presheaves of sets `Q × M ⟶ Q`. -/
def actHom : FunctorToTypes.prod T.Q (forgetPresheaf M) ⟶ T.Q where
  app U := ↾fun x ↦ T.act U x.1 x.2
  naturality U V f := by
    ext x
    exact (T.act_map f x.1 x.2).symm

-- The map `Q × M ⟶ sheafify Q × M` is inverted by sheafification.
lemma W_prodLift_toSheafify :
    J.W (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ toSheafify J T.Q)
      (FunctorToTypes.prod.snd ≫ 𝟙 (forgetPresheaf M))) := by
  have := Presheaf.isLocallyInjective_toSheafify' J T.Q
  have := Presheaf.isLocallySurjective_toSheafify' J T.Q
  exact W_prodLift _ _

/-- The action of `M` on `sheafify Q`, as a map of presheaves of sets: the unique extension of
`actHom` followed by the sheafification map along `Q × M ⟶ sheafify Q × M`
(`prodLift_toSheafify_sheafifyActHom`). -/
noncomputable def sheafifyActHom :
    FunctorToTypes.prod (sheafify J T.Q) (forgetPresheaf M) ⟶ sheafify J T.Q :=
  ((W_prodLift_toSheafify T) _ (isSheaf_sheafify T)).2 (T.actHom ≫ toSheafify J T.Q) |>.choose

-- The action on `sheafify Q` extends the action on `Q`.
lemma prodLift_toSheafify_sheafifyActHom :
    FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ toSheafify J T.Q)
      (FunctorToTypes.prod.snd ≫ 𝟙 (forgetPresheaf M)) ≫ T.sheafifyActHom =
        T.actHom ≫ toSheafify J T.Q :=
  ((W_prodLift_toSheafify T) _ (isSheaf_sheafify T)).2 (T.actHom ≫ toSheafify J T.Q) |>.choose_spec

-- The action on `sheafify Q` extends the action on `Q`, on sections.
lemma sheafifyActHom_app_toSheafify (U : Cᵒᵖ) (q : T.Q.obj U) (m : M.obj.obj U) :
    T.sheafifyActHom.app U ((toSheafify J T.Q).app U q, m) =
      (toSheafify J T.Q).app U (T.act U q m) :=
  congr_hom (congr_app T.prodLift_toSheafify_sheafifyActHom U)
    ((q, m) : (FunctorToTypes.prod T.Q (forgetPresheaf M)).obj U)

-- The action on `sheafify Q` commutes with restriction.
lemma sheafifyActHom_map {U V : Cᵒᵖ} (f : U ⟶ V) (s : (sheafify J T.Q).obj U)
    (m : M.obj.obj U) :
    (sheafify J T.Q).map f (T.sheafifyActHom.app U (s, m)) =
      T.sheafifyActHom.app V ((sheafify J T.Q).map f s, (M.obj.map f).hom m) :=
  (NatTrans.naturality_apply T.sheafifyActHom f
    ((s, m) : (FunctorToTypes.prod (sheafify J T.Q) (forgetPresheaf M)).obj U)).symm

-- Maps from `sheafify Q × H` to a sheaf agree if they agree on the image of `Q × H`.
lemma hom_ext_sheafify_prod {H Z : Cᵒᵖ ⥤ Type (max u v)} (hZ : Presheaf.IsSheaf J Z)
    {α β : FunctorToTypes.prod (sheafify J T.Q) H ⟶ Z}
    (h : ∀ (U : Cᵒᵖ) (q : T.Q.obj U) (x : H.obj U),
      α.app U ((toSheafify J T.Q).app U q, x) = β.app U ((toSheafify J T.Q).app U q, x)) :
    α = β := by
  have := Presheaf.isLocallyInjective_toSheafify' J T.Q
  have := Presheaf.isLocallySurjective_toSheafify' J T.Q
  apply ((W_prodLift (toSheafify J T.Q) (𝟙 H)) Z hZ).1
  ext U x
  exact h U x.1 x.2

-- The action on `sheafify Q` has `s · 0 = s`.
lemma sheafifyActHom_zero (U : Cᵒᵖ) (s : (sheafify J T.Q).obj U) :
    T.sheafifyActHom.app U (s, 0) = s := by
  let α : FunctorToTypes.prod (sheafify J T.Q) (forgetPresheaf M) ⟶ sheafify J T.Q :=
    { app V := ↾fun x ↦ T.sheafifyActHom.app V (x.1, (0 : M.obj.obj V))
      naturality V W f := by
        ext x
        change T.sheafifyActHom.app W ((sheafify J T.Q).map f x.1, (0 : M.obj.obj W)) =
          (sheafify J T.Q).map f (T.sheafifyActHom.app V (x.1, (0 : M.obj.obj V)))
        rw [sheafifyActHom_map, map_zero] }
  have h : α = FunctorToTypes.prod.fst := T.hom_ext_sheafify_prod (isSheaf_sheafify T)
    fun V q x ↦ by
      change T.sheafifyActHom.app V ((toSheafify J T.Q).app V q, (0 : M.obj.obj V)) =
        (toSheafify J T.Q).app V q
      rw [sheafifyActHom_app_toSheafify, T.act_zero]
  exact congr_hom (congr_app h U)
    ((s, (0 : M.obj.obj U)) : (FunctorToTypes.prod (sheafify J T.Q) (forgetPresheaf M)).obj U)

-- The action on `sheafify Q` has `s · (m + m') = (s · m) · m'`.
lemma sheafifyActHom_add (U : Cᵒᵖ) (s : (sheafify J T.Q).obj U) (m m' : M.obj.obj U) :
    T.sheafifyActHom.app U (s, m + m') =
      T.sheafifyActHom.app U (T.sheafifyActHom.app U (s, m), m') := by
  let P := FunctorToTypes.prod (sheafify J T.Q)
    (FunctorToTypes.prod (forgetPresheaf M) (forgetPresheaf M))
  let α : P ⟶ sheafify J T.Q :=
    { app V := ↾fun x ↦ T.sheafifyActHom.app V
        (x.1, (show M.obj.obj V from x.2.1) + (show M.obj.obj V from x.2.2))
      naturality V W f := by
        ext x
        change T.sheafifyActHom.app W ((sheafify J T.Q).map f x.1,
            (M.obj.map f).hom (show M.obj.obj V from x.2.1) +
              (M.obj.map f).hom (show M.obj.obj V from x.2.2)) =
          (sheafify J T.Q).map f (T.sheafifyActHom.app V
            (x.1, (show M.obj.obj V from x.2.1) + (show M.obj.obj V from x.2.2)))
        rw [sheafifyActHom_map, map_add] }
  let β : P ⟶ sheafify J T.Q :=
    { app V := ↾fun x ↦ T.sheafifyActHom.app V (T.sheafifyActHom.app V (x.1, x.2.1), x.2.2)
      naturality V W f := by
        ext x
        change T.sheafifyActHom.app W (T.sheafifyActHom.app W ((sheafify J T.Q).map f x.1,
            (M.obj.map f).hom (show M.obj.obj V from x.2.1)),
              (M.obj.map f).hom (show M.obj.obj V from x.2.2)) =
          (sheafify J T.Q).map f (T.sheafifyActHom.app V (T.sheafifyActHom.app V (x.1, x.2.1),
            x.2.2))
        rw [sheafifyActHom_map, sheafifyActHom_map] }
  have h : α = β := T.hom_ext_sheafify_prod (isSheaf_sheafify T) fun V q x ↦ by
    change T.sheafifyActHom.app V ((toSheafify J T.Q).app V q,
        (show M.obj.obj V from x.1) + (show M.obj.obj V from x.2)) =
      T.sheafifyActHom.app V (T.sheafifyActHom.app V ((toSheafify J T.Q).app V q, x.1), x.2)
    rw [sheafifyActHom_app_toSheafify, sheafifyActHom_app_toSheafify,
      sheafifyActHom_app_toSheafify, T.act_add]
  exact congr_hom (congr_app h U) ((s, (m, m')) : P.obj U)

variable [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]

-- The map `(s, m) ↦ (s, s · m)` from `sheafify Q × M` to `sheafify Q × sheafify Q` is an iso.
lemma isIso_prodLift_sheafifyActHom :
    IsIso (FunctorToTypes.prod.lift FunctorToTypes.prod.fst T.sheafifyActHom) := by
  let φ : FunctorToTypes.prod T.Q (forgetPresheaf M) ⟶ FunctorToTypes.prod T.Q T.Q :=
    FunctorToTypes.prod.lift FunctorToTypes.prod.fst T.actHom
  have hφ : IsIso φ := by
    have (V : Cᵒᵖ) : IsIso (φ.app V) := by
      rw [isIso_iff_bijective]
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
      · have h' : (x.1, T.act V x.1 x.2) = (y.1, T.act V y.1 y.2) := hxy
        obtain ⟨h₁, h₂⟩ := _root_.Prod.mk.inj h'
        rw [h₁] at h₂
        exact _root_.Prod.ext h₁ ((T.bijective V y.1).injective h₂)
      · obtain ⟨m, hm⟩ := (T.bijective V y.1).surjective y.2
        exact ⟨(y.1, m), _root_.Prod.ext rfl hm⟩
    exact NatIso.isIso_of_isIso_app φ
  have hsq : FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ toSheafify J T.Q)
      (FunctorToTypes.prod.snd ≫ 𝟙 (forgetPresheaf M)) ≫
        FunctorToTypes.prod.lift FunctorToTypes.prod.fst T.sheafifyActHom =
      φ ≫ FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ toSheafify J T.Q)
        (FunctorToTypes.prod.snd ≫ toSheafify J T.Q) := by
    ext V x
    · rfl
    · exact T.sheafifyActHom_app_toSheafify V x.1 x.2
  have := Presheaf.isLocallyInjective_toSheafify' J T.Q
  have := Presheaf.isLocallySurjective_toSheafify' J T.Q
  exact (ObjectProperty.isLocal_iff_isIso _ _
    (isSheaf_prod (isSheaf_sheafify T) ((sheafCompose J (forget _)).obj M).property)
    (isSheaf_prod (isSheaf_sheafify T) (isSheaf_sheafify T))).1
    (MorphismProperty.of_precomp _ _ _ (W_prodLift_toSheafify T) (by
      rw [hsq]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ φ) (W_prodLift _ _)))

-- The action of `M(U)` on each section of `sheafify Q` over `U` is simply transitive.
lemma bijective_sheafifyActHom (U : Cᵒᵖ) (s : (sheafify J T.Q).obj U) :
    Function.Bijective fun m : M.obj.obj U ↦ T.sheafifyActHom.app U (s, m) := by
  let Φ := FunctorToTypes.prod.lift FunctorToTypes.prod.fst T.sheafifyActHom
  have := T.isIso_prodLift_sheafifyActHom
  have hb := (isIso_iff_bijective (Φ.app U)).1 inferInstance
  refine ⟨fun m m' h ↦ ?_, fun t ↦ ?_⟩
  · have h' : Φ.app U ((s, m) : (FunctorToTypes.prod _ (forgetPresheaf M)).obj U) =
        Φ.app U ((s, m') : (FunctorToTypes.prod _ (forgetPresheaf M)).obj U) :=
      (congrArg (fun y ↦ ((s, y) : (sheafify J T.Q).obj U × (sheafify J T.Q).obj U)) h :)
    exact (_root_.Prod.mk.inj
      (hb.1 h' : ((s, m) : (sheafify J T.Q).obj U × M.obj.obj U) = (s, m'))).2
  · obtain ⟨x, hx⟩ := hb.2 ((s, t) : (FunctorToTypes.prod _ (sheafify J T.Q)).obj U)
    obtain ⟨h₁, h₂⟩ := _root_.Prod.mk.inj (hx : ((x.1, T.sheafifyActHom.app U x) :
      (sheafify J T.Q).obj U × (sheafify J T.Q).obj U) = (s, t))
    exact ⟨x.2, by rw [← h₂, ← h₁]; rfl⟩

/-- The **sheafification of a locally nonempty pseudo-torsor**: the sheaf `sheafify Q`, with the
unique action of `M` for which the sheafification map `Q ⟶ sheafify Q` is equivariant
(`toSheafify_act`), is an `M`-torsor. -/
noncomputable def sheafify : SheafTorsor M where
  P := (presheafToSheaf J (Type (max u v))).obj T.Q
  act U s m := T.sheafifyActHom.app U (s, m)
  act_zero U s := T.sheafifyActHom_zero U s
  act_add U s m m' := T.sheafifyActHom_add U s m m'
  act_map f s m := T.sheafifyActHom_map f s m
  bijective U s := T.bijective_sheafifyActHom U s
  locallyNonempty X := by
    refine J.superset_covering ?_ (T.locallyNonempty X)
    rintro Y g ⟨q⟩
    exact ⟨(CategoryTheory.toSheafify J T.Q).app _ q⟩

/-- The sheafification map `Q ⟶ sheafify Q`, to the sheaf of sets of the sheafified torsor. -/
noncomputable def toSheafify : T.Q ⟶ T.sheafify.P.obj :=
  CategoryTheory.toSheafify J T.Q

/-- The sheafification map is equivariant: `[q · m] = [q] · m`. -/
theorem toSheafify_act (U : Cᵒᵖ) (q : T.Q.obj U) (m : M.obj.obj U) :
    T.toSheafify.app U (T.act U q m) = T.sheafify.act U (T.toSheafify.app U q) m :=
  (T.sheafifyActHom_app_toSheafify U q m).symm

end PresheafPseudoTorsor

end CategoryTheory
