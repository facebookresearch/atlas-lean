/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import MathlibExt.CategoryTheory.Sites.SheafTorsorClass

/-!
# Pulling back a torsor along a functor of sites

Let `F : D ⥤ C` be a functor between sites `(D, K)` and `(C, J)` that is continuous and
cocontinuous, and let `M` be a sheaf of `R`-modules on `C`. Precomposition with `F` sends sheaves on
`C` to sheaves on `D` (`Functor.sheafPushforwardContinuous`), and an `M`-torsor `P` to a torsor
`P ∘ F` under `M ∘ F` (`CategoryTheory.SheafTorsor.comap`): the action and the bijectivity pass
along `F`, and `P ∘ F` is locally nonempty as `F` is cocontinuous.

* `CategoryTheory.SheafTorsor.torsorClass_comap`: when precomposition with `F` is exact, the class
  of `P ∘ F` is the image of the class of `P` under the induced map on `Ext`, composed with the
  canonical map from the constant sheaf on `D` to `R ∘ F`
  (`CategoryTheory.SheafTorsor.toPushforwardConstantSheaf`).

The extension `0 → M → E_P → R → 0` of `P` and that of `P ∘ F` are built from presheaves that
correspond under precomposition with `F`; sheafifying, the canonical maps
`sheafify (X ∘ F) ⟶ (sheafify X) ∘ F` give a map from the extension of `P ∘ F` to the image of that
of `P`, which is the identity on `M ∘ F`, and the naturality of extension classes gives the formula.
-/

@[expose] public section

universe t w v u v' u'

namespace CategoryTheory

open Opposite Limits

namespace SheafTorsor

section Comap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {R : Type w} [Ring R] {M : Sheaf J (ModuleCat.{w} R)}
  (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]

/-- **The pullback of a torsor along a functor of sites.** For a continuous and cocontinuous functor
`F : D ⥤ C` and an `M`-torsor `P` on `C`, the torsor `P ∘ F` under `M ∘ F`: the sheaf `P ∘ F` on
`D`, on which `M ∘ F` acts through the action of `M` on `P`. It is locally nonempty because `F` is
cocontinuous. -/
def comap (T : SheafTorsor M) : SheafTorsor ((F.sheafPushforwardContinuous _ K J).obj M) where
  P := (F.sheafPushforwardContinuous _ K J).obj T.P
  act U p m := T.act (F.op.obj U) p m
  act_zero _ p := T.act_zero _ p
  act_add _ p m m' := T.act_add _ p m m'
  act_map f p m := T.act_map (F.op.map f) p m
  bijective _ p := T.bijective _ p
  locallyNonempty X := F.cover_lift K J (T.locallyNonempty (F.obj X))

-- The sheaf underlying the pullback.
@[simp]
lemma comap_P (T : SheafTorsor M) : (T.comap F).P = (F.sheafPushforwardContinuous _ K J).obj T.P :=
  rfl

-- The action on the pullback.
lemma comap_act (T : SheafTorsor M) (U : Dᵒᵖ) (p : T.P.obj.obj (F.op.obj U))
    (m : M.obj.obj (F.op.obj U)) : (T.comap (K := K) F).act U p m = T.act (F.op.obj U) p m :=
  rfl

end Comap

section Class

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u} [Category.{v} D] {K : GrothendieckTopology D}
  {R : Type (max u v)} [Ring R] {M : Sheaf J (ModuleCat.{max u v} R)}
  (F : D ⥤ C) [F.IsContinuous K J]
  [HasSheafify J (ModuleCat.{max u v} R)] [HasSheafify K (ModuleCat.{max u v} R)]

-- The restriction along `F` of `X ⟶ sheafify X`.
private noncomputable def restrictToSheafify (X : Cᵒᵖ ⥤ ModuleCat.{max u v} R) :
    F.op ⋙ X ⟶ (sheafToPresheaf K _).obj
      ((F.sheafPushforwardContinuous _ K J).obj ((presheafToSheaf J _).obj X)) :=
  Functor.whiskerLeft F.op (toSheafify J X)

omit [HasSheafify K (ModuleCat.{max u v} R)] in
private lemma restrictToSheafify_app (X : Cᵒᵖ ⥤ ModuleCat.{max u v} R) (U : Dᵒᵖ) :
    (restrictToSheafify (K := K) F X).app U = (toSheafify J X).app (F.op.obj U) := rfl

-- The canonical map `sheafify (X ∘ F) ⟶ (sheafify X) ∘ F`, adjoint to `restrictToSheafify`.
private noncomputable def sheafifyComap (X : Cᵒᵖ ⥤ ModuleCat.{max u v} R) :
    (presheafToSheaf K _).obj (F.op ⋙ X) ⟶
      (F.sheafPushforwardContinuous _ K J).obj ((presheafToSheaf J _).obj X) :=
  ((sheafificationAdjunction K _).homEquiv _ _).symm (restrictToSheafify F X)

-- `sheafifyComap` is natural in the presheaf.
private lemma sheafifyComap_naturality {X Y : Cᵒᵖ ⥤ ModuleCat.{max u v} R} (g : X ⟶ Y) :
    (presheafToSheaf K _).map (Functor.whiskerLeft F.op g) ≫ sheafifyComap F Y =
      sheafifyComap F X ≫
        (F.sheafPushforwardContinuous _ K J).map ((presheafToSheaf J _).map g) := by
  apply ((sheafificationAdjunction K _).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [sheafifyComap, Equiv.apply_symm_apply]
  ext U : 2
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, restrictToSheafify_app]
  have := NatTrans.congr_app (toSheafify_naturality J g) (F.op.obj U)
  simp only [NatTrans.comp_app] at this
  exact this

/-- The canonical map from the constant sheaf `R` on `D` to the pushforward along `F` of the
constant sheaf `R` on `C`: the map `sheafify (R ∘ F) ⟶ (sheafify R) ∘ F` adjoint to the restriction
of `R ⟶ sheafify R` along `F`. -/
noncomputable def toPushforwardConstantSheaf :
    (constantSheaf K (ModuleCat.{max u v} R)).obj (ModuleCat.of R R) ⟶
      (F.sheafPushforwardContinuous _ K J).obj
        ((constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) :=
  ((sheafificationAdjunction K _).homEquiv _ _).symm
    (Functor.whiskerLeft F.op (toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))))

private lemma toPushforwardConstantSheaf_eq :
    toPushforwardConstantSheaf (K := K) (J := J) (R := R) F =
      sheafifyComap F ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R)) := rfl

-- On a sheaf `M`, `sheafifyComap` is the identity of `M ∘ F` up to the counit isomorphisms.
private lemma sheafifyComap_sheaf :
    sheafifyComap F M.obj ≫ (F.sheafPushforwardContinuous _ K J).map (sheafifyIso (M := M)).hom =
      (sheafifyIso (M := (F.sheafPushforwardContinuous _ K J).obj M)).hom := by
  apply ((sheafificationAdjunction K (ModuleCat.{max u v} R)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  simp only [sheafifyComap, Equiv.apply_symm_apply]
  erw [Adjunction.homEquiv_unit]
  ext U : 2
  have h1 := NatTrans.congr_app
    ((sheafificationAdjunction J (ModuleCat.{max u v} R)).right_triangle_components M) (F.op.obj U)
  have h2 := NatTrans.congr_app
    ((sheafificationAdjunction K (ModuleCat.{max u v} R)).right_triangle_components
      ((F.sheafPushforwardContinuous _ K J).obj M)) U
  simp only [NatTrans.comp_app, NatTrans.id_app, sheafificationAdjunction_unit_app] at h1 h2
  simp only [NatTrans.comp_app, restrictToSheafify_app, sheafifyIso, asIso_hom]
  exact h1.trans h2.symm

variable [F.IsCocontinuous K J]
  [(F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J).Additive]

-- The map from the sheafified presheaf sequence of `P ∘ F` to the image of that of `P`: the
-- presheaf sequence of `P ∘ F` is that of `P` restricted along `F`, so `sheafifyComap` maps the
-- one to the other.
private noncomputable def presheafSequenceComap (T : SheafTorsor M) :
    (T.comap (K := K) F).extensionPresheafSequence.map (presheafToSheaf K _) ⟶
      (T.extensionPresheafSequence.map (presheafToSheaf J _)).map
        (F.sheafPushforwardContinuous _ K J) :=
  ShortComplex.homMk (sheafifyComap F M.obj) (sheafifyComap F T.extensionPresheaf)
    (sheafifyComap F ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R)))
    (sheafifyComap_naturality (K := K) F T.extensionPresheafι).symm
    (sheafifyComap_naturality (K := K) F T.extensionPresheafπ).symm

-- The map from the extension of `P ∘ F` to the image of the extension of `P`.
private noncomputable def extensionSequenceComap (T : SheafTorsor M) :
    (T.comap (K := K) F).extensionSequence ⟶
      T.extensionSequence.map (F.sheafPushforwardContinuous _ K J) :=
  (T.comap (K := K) F).extensionSequenceIso.inv ≫ presheafSequenceComap F T ≫
    (F.sheafPushforwardContinuous _ K J).mapShortComplex.map T.extensionSequenceIso.hom

-- Its first component is the identity of `M ∘ F`.
private lemma extensionSequenceComap_τ₁ (T : SheafTorsor M) :
    (extensionSequenceComap (K := K) F T).τ₁ = 𝟙 _ := by
  have h : (extensionSequenceComap (K := K) F T).τ₁ =
      (sheafifyIso (M := (F.sheafPushforwardContinuous _ K J).obj M)).inv ≫
        sheafifyComap F M.obj ≫
          (F.sheafPushforwardContinuous _ K J).map (sheafifyIso (M := M)).hom := rfl
  rw [h]
  exact (Iso.inv_comp_eq _).2 ((sheafifyComap_sheaf F).trans (Category.comp_id _).symm)

-- Its last component is `toPushforwardConstantSheaf`.
private lemma extensionSequenceComap_τ₃ (T : SheafTorsor M) :
    (extensionSequenceComap (K := K) F T).τ₃ = toPushforwardConstantSheaf F := by
  have h : (extensionSequenceComap (K := K) F T).τ₃ =
      𝟙 _ ≫ sheafifyComap F ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R)) ≫
        (F.sheafPushforwardContinuous _ K J).map (𝟙 _) := rfl
  rw [h, Functor.map_id, Category.id_comp, Category.comp_id, toPushforwardConstantSheaf_eq]

/-- **The class of a pulled-back torsor.** Let `F : D ⥤ C` be a continuous and cocontinuous
functor of sites such that precomposition with `F`, from sheaves of `R`-modules on `C` to sheaves
on `D`, is exact. For an `M`-torsor `P` on `C`, the class of `P ∘ F` (`comap`) in
`Ext¹(R_D, M ∘ F)` is the image of the class of `P` under the map
`Ext¹(R_C, M) → Ext¹(R_C ∘ F, M ∘ F)` induced by precomposition with `F`, composed with the
canonical map `R_D ⟶ R_C ∘ F` (`toPushforwardConstantSheaf`). -/
theorem torsorClass_comap [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
    [K.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [K.PreservesSheafification (forget (ModuleCat.{max u v} R))]
    [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]
    [HasExt.{t} (Sheaf K (ModuleCat.{max u v} R))]
    [PreservesFiniteLimits (F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J)]
    [PreservesFiniteColimits (F.sheafPushforwardContinuous (ModuleCat.{max u v} R) K J)]
    (T : SheafTorsor M) :
    (T.comap (K := K) F).torsorClass.{t} = (Abelian.Ext.mk₀ (toPushforwardConstantSheaf F)).comp
      (Abelian.Ext.mapExactFunctor (F.sheafPushforwardContinuous _ K J) T.torsorClass.{t})
      (zero_add 1) := by
  have key := ShortComplex.ShortExact.extClass_naturality
    (T.comap (K := K) F).extensionSequence_shortExact
    (T.extensionSequence_shortExact.map_of_exact (F.sheafPushforwardContinuous _ K J))
    (extensionSequenceComap F T)
  have e := Abelian.Ext.mapExactFunctor_extClass (F.sheafPushforwardContinuous _ K J)
    T.extensionSequence_shortExact
  rw [extensionSequenceComap_τ₁, extensionSequenceComap_τ₃, ← e] at key
  exact (Abelian.Ext.comp_mk₀_id _).symm.trans key

end Class

end SheafTorsor

end CategoryTheory
