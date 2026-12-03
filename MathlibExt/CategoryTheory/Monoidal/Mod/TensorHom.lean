/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/-
Completed Apache source port from TauCeti, commit 62bbc0596dc3539d488232e4e924a338548ea0a9.
Original copyright and authors are retained; module/namespace paths are adapted for Atlas.
Source: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/TauCeti/CategoryTheory/Monoidal/Mod/InternalHom.lean
License: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/LICENSE
-/

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Tensoring modules and ambient internal Homs

For a monoid object in a closed monoidal category, tensoring a left module on the right by
an ambient object is left adjoint to the object of linear maps out of that module. The
linear-map object is the equalizer of precomposition by the source action and
postcomposition by the target action. The construction needs ambient equalizers and
closedness, with no braiding or commutativity assumption.

Tensor-module maps, unit comparisons, the linear-map inclusion and its universal
factorization retain their explicit underlying carriers and morphisms.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc.
  13 (2000), Section 2.2.
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj MonoidalClosed Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- With `A` acting on the left factor, `M ⊗ K` is a left `A`-module.
For the regular module the carrier is `A ⊗ K`, with multiplication on the first factor. -/
@[instance_reducible]
def tensorLeftModObj (M : Mod C A) (K : C) : ModObj A (M.X ⊗ K) where
  smul := (α_ A M.X K).inv ≫ γ[A, M.X] ▷ K
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
    simp
  mul_smul := by
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso, Category.assoc,
      whiskerLeft_comp]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ModObj.mul_smul_self]
    simp only [comp_whiskerRight, associator_inv_naturality_middle_assoc]
    have h : (α_ (A ⊗ A) M.X K).inv ≫ (α_ A A M.X).hom ▷ K =
        (α_ A A (M.X ⊗ K)).hom ≫ A ◁ (α_ A M.X K).inv ≫ (α_ A (A ⊗ M.X) K).inv := by
      monoidal
    simp [reassoc_of% h]

/-- Tensoring a left `A`-module `M` on the right: `K ↦ M ⊗ K`, with `A` acting on `M`. -/
-- An abbreviation so that the underlying objects are tensor products without transports.
abbrev tensorLeft (M : Mod C A) : C ⥤ Mod C A where
  obj K := letI := tensorLeftModObj M K; ⟨M.X ⊗ K⟩
  map {K L} f := by
    letI := tensorLeftModObj M K
    letI := tensorLeftModObj M L
    exact Hom.mk' (M.X ◁ f) (by
      dsimp only [ModObj.smul, tensorLeftModObj]
      simp only [selfLeftAction_actionHomRight, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange])
  map_id K := by ext; simp
  map_comp f g := by ext; simp

/-- The action on `M ⊗ K` is the action on `M`. -/
@[simp]
lemma tensorLeft_smul (M : Mod C A) (K : C) :
    ((tensorLeft M).obj K).mod.smul = (α_ A M.X K).inv ≫ γ[A, M.X] ▷ K := (rfl)

/-- Tensor a module on the right by an object, retaining its action on the left factor. -/
abbrev tensorRight (V : C) : Mod C A ⥤ Mod C A where
  obj M := (Mod.tensorLeft M).obj V
  map {M N} f := Hom.mk' (M := (Mod.tensorLeft M).obj V)
    (N := (Mod.tensorLeft N).obj V) (f.hom ▷ V) (by
    simp only [tensorLeft_smul, selfLeftAction_actionHomRight, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      IsModHom.smul_hom, comp_whiskerRight, selfLeftAction_actionHomRight])
  map_id M := by ext; simp
  map_comp f g := by ext; simp

/-- Tensoring a module with the unit object gives back the module: the right unitor
`M ⊗ 𝟙 ≅ M` is `A`-linear. -/
def tensorLeftUnitIso (M : Mod C A) : (tensorLeft M).obj (𝟙_ C) ≅ M where
  hom := Hom.mk' (ρ_ M.X).hom (by simp)
  inv := Hom.mk' (ρ_ M.X).inv (by simp)

-- The body of `tensorLeftUnitIso` is not exposed, so its projections are proved with `by rfl`.
/-- The isomorphism `M ⊗ 𝟙 ≅ M` is the right unitor. -/
@[simp]
lemma tensorLeftUnitIso_hom_hom (M : Mod C A) : (tensorLeftUnitIso M).hom.hom = (ρ_ M.X).hom := by
  rfl

/-- The inverse of the isomorphism `M ⊗ 𝟙 ≅ M` is the inverse right unitor. -/
@[simp]
lemma tensorLeftUnitIso_inv_hom (M : Mod C A) : (tensorLeftUnitIso M).inv.hom = (ρ_ M.X).inv := by
  rfl

section ihom

variable [MonoidalClosed C]

/-- Precomposition with the action of `A` on `M`, as a map `[M, N] ⟶ [A ⊗ M, N]`. -/
@[expose]
noncomputable def ihomPrecomp (M N : Mod C A) :
    (M.X ⟶[C] N.X) ⟶ ((A ⊗ M.X) ⟶[C] N.X) :=
  (MonoidalClosed.pre γ[A, M.X]).app N.X

/-- Postcomposition with the action of `A` on `N`, as a map `[M, N] ⟶ [A ⊗ M, N]`. -/
@[expose]
noncomputable def ihomPostcomp (M N : Mod C A) :
    (M.X ⟶[C] N.X) ⟶ ((A ⊗ M.X) ⟶[C] N.X) :=
  curry ((α_ A M.X _).hom ≫ A ◁ (ihom.ev M.X).app N.X ≫ γ[A, N.X])

/-- A map `K ⟶ [M, N]` equalizes precomposition with the action on `M` and postcomposition with
the action on `N` exactly when its uncurried form `M ⊗ K ⟶ N` is `A`-linear. -/
lemma comp_ihomPrecomp_eq_iff {M N : Mod C A} {K : C} (f : K ⟶ (M.X ⟶[C] N.X)) :
    f ≫ ihomPrecomp M N = f ≫ ihomPostcomp M N ↔
      (α_ A M.X K).inv ≫ γ[A, M.X] ▷ K ≫ uncurry f = A ◁ uncurry f ≫ γ[A, N.X] := by
  conv_lhs => rw [← curry_uncurry f]
  rw [ihomPrecomp, ihomPostcomp, curry_pre_app, ← curry_natural_left,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_curry_ihom_ev_app,
    curry_injective.eq_iff, Iso.inv_comp_eq]

variable [HasEqualizers C]

/-- The object `Hom_A(M, -)` of `A`-linear maps out of a left `A`-module `M`. Its value at `N`
is the equalizer of precomposition with the action on `M` and postcomposition with the action
on `N`, as maps `[M, N] ⇉ [A ⊗ M, N]` of internal homs. -/
noncomputable def ihom (M : Mod C A) : Mod C A ⥤ C where
  obj N := equalizer (ihomPrecomp M N) (ihomPostcomp M N)
  map {N N'} g := equalizer.lift (equalizer.ι _ _ ≫ (CategoryTheory.ihom M.X).map g.hom) (by
    rw [comp_ihomPrecomp_eq_iff, uncurry_natural_right, whiskerLeft_comp, Category.assoc,
      reassoc_of% (comp_ihomPrecomp_eq_iff _).1 (equalizer.condition _ _)]
    simp)
  map_id N := by ext; simp
  map_comp f g := by ext; simp

/-- The inclusion `Hom_A(M, N) ⟶ [M, N]` of `A`-linear maps into all maps. -/
noncomputable def ihomι (M N : Mod C A) : (ihom M).obj N ⟶ (M.X ⟶[C] N.X) :=
  equalizer.ι _ _

instance (M N : Mod C A) : Mono (ihomι M N) :=
  equalizer.ι_mono

/-- The inclusion of `A`-linear maps equalizes precomposition with the source action and
postcomposition with the target action. -/
@[reassoc]
lemma ihom_ι_condition (M N : Mod C A) :
    ihomι M N ≫ ihomPrecomp M N = ihomι M N ≫ ihomPostcomp M N :=
  equalizer.condition _ _

/-- The defining fork of `Hom_A(M, N)` is a limit of the two action maps. -/
noncomputable def ihomIsLimit (M N : Mod C A) :
    IsLimit (Fork.ofι (ihomι M N) (ihom_ι_condition M N)) :=
  equalizerIsEqualizer _ _

/-- Maps into `Hom_A(M, N)` are determined by their composites with the inclusion into
`[M, N]`. -/
@[ext]
lemma ihom_hom_ext {M N : Mod C A} {K : C} {f g : K ⟶ (ihom M).obj N}
    (h : f ≫ ihomι M N = g ≫ ihomι M N) : f = g :=
  (cancel_mono _).1 h

/-- Maps into `Hom_A(M, N)` are determined by their uncurried forms `M ⊗ K ⟶ N`. -/
lemma ihom_hom_ext_uncurry {M N : Mod C A} {K : C} {f g : K ⟶ (ihom M).obj N}
    (h : M.X ◁ f ≫ uncurry (ihomι M N) = M.X ◁ g ≫ uncurry (ihomι M N)) : f = g := by
  ext
  apply uncurry_injective
  simpa only [uncurry_natural_left] using h

/-- The inclusion of `A`-linear maps is natural in the target module. -/
@[reassoc (attr := simp)]
lemma ihom_map_comp_ihomι (M : Mod C A) {N N' : Mod C A} (g : N ⟶ N') :
    (ihom M).map g ≫ ihomι M N' = ihomι M N ≫ (CategoryTheory.ihom M.X).map g.hom :=
  equalizer.lift_ι _ _

/-- A map `K ⟶ [M, N]` whose uncurried form `M ⊗ K ⟶ N` is `A`-linear factors through
`Hom_A(M, N)`. -/
noncomputable def ihomLift {M N : Mod C A} {K : C} (f : K ⟶ (M.X ⟶[C] N.X))
    (hf : (α_ A M.X K).inv ≫ γ[A,M.X] ▷ K ≫ uncurry f = A ◁ uncurry f ≫ γ[A,N.X]) :
    K ⟶ (ihom M).obj N :=
  equalizer.lift f ((comp_ihomPrecomp_eq_iff f).2 hf)

/-- The factorization through `Hom_A(M, N)` recovers the given map. -/
@[reassoc (attr := simp)]
lemma ihomLift_ihomι {M N : Mod C A} {K : C} (f : K ⟶ (M.X ⟶[C] N.X))
    (hf : (α_ A M.X K).inv ≫ γ[A,M.X] ▷ K ≫ uncurry f = A ◁ uncurry f ≫ γ[A,N.X]) :
    ihomLift f hf ≫ ihomι M N = f :=
  equalizer.lift_ι _ _

/-- Evaluation of `A`-linear maps is natural in the target module. -/
lemma whiskerLeft_ihom_map_comp_uncurry_ihomι (M : Mod C A) {N N' : Mod C A}
    (g : N ⟶ N') :
    M.X ◁ (ihom M).map g ≫ uncurry (ihomι M N') = uncurry (ihomι M N) ≫ g.hom := by
  rw [← uncurry_natural_left, ihom_map_comp_ihomι, uncurry_natural_right]

/-- The uncurried inclusion `M ⊗ Hom_A(M, N) ⟶ N`, evaluation of `A`-linear maps, is
`A`-linear. -/
@[reassoc]
lemma smul_comp_uncurry_ihomι (M N : Mod C A) :
    (α_ A M.X _).inv ≫ γ[A, M.X] ▷ _ ≫ uncurry (ihomι M N) =
      A ◁ uncurry (ihomι M N) ≫ γ[A, N.X] :=
  (comp_ihomPrecomp_eq_iff _).1 (equalizer.condition _ _)

/-- Module maps `M ⊗ K ⟶ N` correspond to maps `K ⟶ Hom_A(M, N)` by currying. -/
noncomputable def ihomHomEquiv (M : Mod C A) (K : C) (N : Mod C A) :
    ((tensorLeft M).obj K ⟶ N) ≃ (K ⟶ (ihom M).obj N) where
  toFun f := ihomLift (curry f.hom) (by
    have hf := f.isModHom.smul_hom
    rw [tensorLeft_smul, selfLeftAction_actionHomRight, Category.assoc] at hf
    rw [uncurry_curry, hf])
  invFun g := Hom.mk' (uncurry (g ≫ ihomι M N)) (by
    simp only [tensorLeft_smul, selfLeftAction_actionHomRight, uncurry_natural_left,
      Category.assoc]
    rw [whiskerLeft_comp_assoc, ← smul_comp_uncurry_ihomι, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc])
  left_inv f := by ext; simp
  right_inv g := by ext; simp

/-- Currying a module map `M ⊗ K ⟶ N` into `Hom_A(M, N)`, followed by the inclusion into
`[M, N]`, is the ordinary currying. -/
@[reassoc (attr := simp)]
lemma ihomHomEquiv_apply_comp_ihomι (M : Mod C A) {K : C} {N : Mod C A}
    (f : (tensorLeft M).obj K ⟶ N) :
    ihomHomEquiv M K N f ≫ ihomι M N = curry f.hom := by
  simp [ihomHomEquiv]

/-- The inverse bijection uncurries a map `K ⟶ Hom_A(M, N)`. -/
@[simp]
lemma ihomHomEquiv_symm_apply_hom (M : Mod C A) {K : C} {N : Mod C A}
    (g : K ⟶ (ihom M).obj N) :
    ((ihomHomEquiv M K N).symm g).hom = uncurry (g ≫ ihomι M N) := (rfl)

/-- The adjunction `M ⊗ - ⊣ Hom_A(M, -)` between `C` and left `A`-modules. -/
noncomputable def ihomAdjunction (M : Mod C A) : tensorLeft M ⊣ ihom M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := ihomHomEquiv M
      homEquiv_naturality_left_symm := by
        intro K K' N f g
        ext
        rw [ihomHomEquiv_symm_apply_hom, comp_hom', ihomHomEquiv_symm_apply_hom, Category.assoc,
          uncurry_natural_left]
        rfl
      homEquiv_naturality_right := by
        intro K N N' f g
        ext
        rw [ihomHomEquiv_apply_comp_ihomι, Category.assoc, ihom_map_comp_ihomι,
          ihomHomEquiv_apply_comp_ihomι_assoc, comp_hom', curry_natural_right] }

/-- The bijection of the adjunction `M ⊗ - ⊣ Hom_A(M, -)` is given by currying. -/
@[simp]
lemma ihomAdjunction_homEquiv (M : Mod C A) :
    (ihomAdjunction M).homEquiv = ihomHomEquiv M :=
  Adjunction.mkOfHomEquiv_homEquiv _

/-- The counit of the adjunction `M ⊗ - ⊣ Hom_A(M, -)` evaluates `A`-linear maps. -/
@[simp]
lemma ihomAdjunction_counit_app_hom (M N : Mod C A) :
    ((ihomAdjunction M).counit.app N).hom = uncurry (ihomι M N) := by
  simp only [ihomAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  exact (ihomHomEquiv_symm_apply_hom M (𝟙 _)).trans (by rw [Category.id_comp]; rfl)

end ihom

end CategoryTheory.Mod
