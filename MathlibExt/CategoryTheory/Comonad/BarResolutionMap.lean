/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.PowerMap
public import MathlibExt.CategoryTheory.Comonad.BarResolution

/-!
# Actual bar maps induced by native comonad morphisms

The power transformation of a native comonad morphism gives a map of the existing raw bar
data. Native reversal on data and the existing augmented-data conversion produce the map
of the canonical augmented bars. The augmentation point is unchanged. Identity,
composition, coefficient naturality and actual comonad isomorphisms are retained.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace CategoryTheory.Comonad

variable {C : Type u} [Category.{v} C] {G H J : Comonad C}

/-- The native power transformation defines a map of the existing preliminary bar data. -/
def resolutionRawChange (φ : G ⟶ H) (M : C) :
    resolutionRawData G M ⟶ resolutionRawData H M where
  app n := (powerMap φ (n + 1)).app M
  w_δ i := powerMap_epsilonAtPos φ _ i M
  w_σ i := powerMap_deltaAtPos φ _ i M

/-- Native reversal of the raw-data map preserves the standard bar indexing. -/
def resolutionDataChange (φ : G ⟶ H) (M : C) : resolutionData G M ⟶ resolutionData H M :=
  SimplicialObject.Data.revHom (resolutionRawChange φ M)

/-- Every standard-indexed bar component is the actual comonad power map. -/
@[simp]
theorem resolutionDataChange_app (φ : G ⟶ H) (M : C) (n : ℕ) :
    (resolutionDataChange φ M).app n = (powerMap φ (n + 1)).app M := rfl

/-- Counit compatibility extends the same bar-data map to augmented data with identity point. -/
def resolutionAugmentedDataChange (φ : G ⟶ H) (M : C) :
    resolutionAugmentedData G M ⟶ resolutionAugmentedData H M where
  left := resolutionDataChange φ M
  right := 𝟙 M
  w := by
    apply SimplicialObject.Data.hom_eq_of_app_zero_eq
    change (powerMap φ 1).app M ≫ H.ε.app M = G.ε.app M ≫ 𝟙 M
    calc
      (powerMap φ 1).app M ≫ H.ε.app M = φ.app M ≫ H.ε.app M :=
        congrArg (fun a : G.obj M ⟶ H.obj M => a ≫ H.ε.app M) (powerMap_one_app φ M)
      _ = G.ε.app M := φ.app_ε M
      _ = G.ε.app M ≫ 𝟙 M := (Category.comp_id (G.ε.app M)).symm

/-- Identity comonad changes retain the same actual standard bar data. -/
@[simp]
theorem resolutionDataChange_id (G : Comonad C) (M : C) :
    resolutionDataChange (𝟙 G) M = 𝟙 (resolutionData G M) := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  change (powerMap (𝟙 G) (n + 1)).app M = 𝟙 _
  exact congrArg (fun α => α.app M) (powerMap_id G (n + 1))

/-- Standard bar-data maps compose as the original comonad morphisms do. -/
theorem resolutionDataChange_comp (φ : G ⟶ H) (ψ : H ⟶ J) (M : C) :
    resolutionDataChange φ M ≫ resolutionDataChange ψ M = resolutionDataChange (φ ≫ ψ) M := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  change (powerMap φ (n + 1)).app M ≫ (powerMap ψ (n + 1)).app M =
    (powerMap (φ ≫ ψ) (n + 1)).app M
  exact (congrArg (fun α => α.app M) (powerMap_comp φ ψ (n + 1))).symm

/-- Identity changes retain the point and the full augmented bar-data object. -/
@[simp]
theorem resolutionAugmentedDataChange_id (G : Comonad C) (M : C) :
    resolutionAugmentedDataChange (𝟙 G) M = 𝟙 (resolutionAugmentedData G M) := by
  apply Comma.hom_ext
  · exact resolutionDataChange_id G M
  · rfl

/-- Comonad changes compose on the whole augmented bar data. -/
theorem resolutionAugmentedDataChange_comp (φ : G ⟶ H) (ψ : H ⟶ J) (M : C) :
    resolutionAugmentedDataChange φ M ≫ resolutionAugmentedDataChange ψ M =
      resolutionAugmentedDataChange (φ ≫ ψ) M := by
  apply Comma.hom_ext
  · exact resolutionDataChange_comp φ ψ M
  · change 𝟙 M ≫ 𝟙 M = 𝟙 M
    exact Category.id_comp _

/-- The canonical bar map is obtained through the existing augmented-data functor. -/
def resolutionChange (φ : G ⟶ H) (M : C) : resolutionAugmented G M ⟶ resolutionAugmented H M :=
  (SimplicialObject.Data.Augmented.toSimplicialFunctor (C := C)).map
    (resolutionAugmentedDataChange φ M)

/-- The actual left component in each bar degree is its native power transformation. -/
@[simp]
theorem resolutionChange_left_app (φ : G ⟶ H) (M : C) (n : ℕ) :
    (resolutionChange φ M).left.app (op ⦋n⦌) = (powerMap φ (n + 1)).app M := rfl

/-- The actual augmentation-point map is the identity. -/
@[simp]
theorem resolutionChange_right (φ : G ⟶ H) (M : C) : (resolutionChange φ M).right = 𝟙 M := rfl

/-- The bar map's augmentation square is the native augmented-map equation. -/
@[reassoc]
theorem resolutionChange_augmentation (φ : G ⟶ H) (M : C) :
    (resolutionChange φ M).left ≫ (resolutionAugmented H M).hom =
      (resolutionAugmented G M).hom ≫ (SimplicialObject.const C).map (𝟙 M) :=
  (resolutionChange φ M).w

/-- Identity comonad changes produce the actual identity augmented map. -/
@[simp]
theorem resolutionChange_id (G : Comonad C) (M : C) :
    resolutionChange (𝟙 G) M = 𝟙 (resolutionAugmented G M) := by
  calc
    _ = (SimplicialObject.Data.Augmented.toSimplicialFunctor (C := C)).map
        (𝟙 (resolutionAugmentedData G M)) :=
      congrArg (SimplicialObject.Data.Augmented.toSimplicialFunctor (C := C)).map
        (resolutionAugmentedDataChange_id G M)
    _ = _ := (SimplicialObject.Data.Augmented.toSimplicialFunctor (C := C)).map_id _

/-- The canonical augmented bar maps retain composition of comonad morphisms. -/
@[reassoc]
theorem resolutionChange_comp (φ : G ⟶ H) (ψ : H ⟶ J) (M : C) :
    resolutionChange φ M ≫ resolutionChange ψ M = resolutionChange (φ ≫ ψ) M := by
  let T : SimplicialObject.Data.Augmented C ⥤ SimplicialObject.Augmented C :=
    SimplicialObject.Data.Augmented.toSimplicialFunctor
  let a : resolutionAugmentedData G M ⟶ resolutionAugmentedData H M :=
    resolutionAugmentedDataChange φ M
  let b : resolutionAugmentedData H M ⟶ resolutionAugmentedData J M :=
    resolutionAugmentedDataChange ψ M
  let d : resolutionAugmentedData G M ⟶ resolutionAugmentedData J M :=
    resolutionAugmentedDataChange (φ ≫ ψ) M
  change T.map a ≫ T.map b = T.map d
  exact (T.map_comp a b).symm.trans
    (congrArg T.map (resolutionAugmentedDataChange_comp φ ψ M))

/-- A coefficient map commutes with the native comonad change on standard bar data. -/
theorem resolutionDataChange_naturality (φ : G ⟶ H) {M N : C} (f : M ⟶ N) :
    resolutionDataChange φ M ≫ resolutionDataHom H f =
      resolutionDataHom G f ≫ resolutionDataChange φ N := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  change (powerMap φ (n + 1)).app M ≫ (comonadPow H (n + 1)).map f =
    (comonadPow G (n + 1)).map f ≫ (powerMap φ (n + 1)).app N
  exact ((powerMap φ (n + 1)).naturality f).symm

/-- The whole augmented-data change retains coefficient naturality. -/
theorem resolutionAugmentedDataChange_naturality (φ : G ⟶ H) {M N : C} (f : M ⟶ N) :
    resolutionAugmentedDataChange φ M ≫ resolutionAugmentedDataHom H f =
      resolutionAugmentedDataHom G f ≫ resolutionAugmentedDataChange φ N := by
  apply Comma.hom_ext
  · exact resolutionDataChange_naturality φ f
  · change 𝟙 M ≫ f = f ≫ 𝟙 N
    rw [Category.id_comp, Category.comp_id]

/-- Actual coefficient maps commute with the canonical augmented comonad-change map. -/
@[reassoc]
theorem resolutionChange_naturality (φ : G ⟶ H) {M N : C} (f : M ⟶ N) :
    resolutionChange φ M ≫ resolutionHom H f = resolutionHom G f ≫ resolutionChange φ N := by
  let T : SimplicialObject.Data.Augmented C ⥤ SimplicialObject.Augmented C :=
    SimplicialObject.Data.Augmented.toSimplicialFunctor
  let aM : resolutionAugmentedData G M ⟶ resolutionAugmentedData H M :=
    resolutionAugmentedDataChange φ M
  let aN : resolutionAugmentedData G N ⟶ resolutionAugmentedData H N :=
    resolutionAugmentedDataChange φ N
  let bG : resolutionAugmentedData G M ⟶ resolutionAugmentedData G N :=
    resolutionAugmentedDataHom G f
  let bH : resolutionAugmentedData H M ⟶ resolutionAugmentedData H N :=
    resolutionAugmentedDataHom H f
  change T.map aM ≫ T.map bH = T.map bG ≫ T.map aN
  calc
    T.map aM ≫ T.map bH = T.map (aM ≫ bH) := (T.map_comp aM bH).symm
    _ = T.map (bG ≫ aN) :=
      congrArg T.map (resolutionAugmentedDataChange_naturality φ f)
    _ = T.map bG ≫ T.map aN := T.map_comp bG aN

/-- The canonical bar change is a natural transformation of the objectwise bar functors. -/
def resolutionChangeNatTrans (φ : G ⟶ H) :
    resolutionAugmentedFunctor G ⟶ resolutionAugmentedFunctor H where
  app M := resolutionChange φ M
  naturality {M N} f := by
    change resolutionHom G f ≫ resolutionChange φ N =
      resolutionChange φ M ≫ resolutionHom H f
    exact (resolutionChange_naturality φ f).symm

/-- The existing bar construction is functorial in the native comonad. -/
def resolutionComonadFunctor : Comonad C ⥤ C ⥤ SimplicialObject.Augmented C where
  obj G := resolutionAugmentedFunctor G
  map φ := resolutionChangeNatTrans φ
  map_id G := by
    apply NatTrans.ext
    funext M
    change resolutionChange (𝟙 G) M = 𝟙 (resolutionAugmented G M)
    exact resolutionChange_id G M
  map_comp φ ψ := by
    apply NatTrans.ext
    funext M
    change resolutionChange (φ ≫ ψ) M = resolutionChange φ M ≫ resolutionChange ψ M
    exact (resolutionChange_comp φ ψ M).symm

/-- An actual comonad isomorphism induces the canonical isomorphism of augmented bars. -/
def resolutionIso (e : G ≅ H) (M : C) : resolutionAugmented G M ≅ resolutionAugmented H M :=
  ((resolutionComonadFunctor (C := C)).mapIso e).app M

/-- The forward bar iso is the actual forward comonad change map. -/
@[simp]
theorem resolutionIso_hom (e : G ≅ H) (M : C) : (resolutionIso e M).hom =
    resolutionChange e.hom M := rfl

/-- The inverse bar iso is the actual inverse comonad change map. -/
@[simp]
theorem resolutionIso_inv (e : G ≅ H) (M : C) : (resolutionIso e M).inv =
    resolutionChange e.inv M := rfl

/-- The canonical augmented bar iso retains identity comonad isomorphisms. -/
@[simp]
theorem resolutionIso_refl (G : Comonad C) (M : C) :
    resolutionIso (Iso.refl G) M = Iso.refl _ := by
  apply Iso.ext
  exact resolutionChange_id G M

/-- Composition of actual comonad isomorphisms composes the canonical augmented bar isos. -/
theorem resolutionIso_trans (e : G ≅ H) (e' : H ≅ J) (M : C) :
    resolutionIso (e ≪≫ e') M = resolutionIso e M ≪≫ resolutionIso e' M := by
  apply Iso.ext
  exact (resolutionChange_comp e.hom e'.hom M).symm

/-- Reversing a comonad iso reverses its actual augmented bar iso. -/
@[simp]
theorem resolutionIso_symm (e : G ≅ H) (M : C) :
    resolutionIso e.symm M = (resolutionIso e M).symm := by
  apply Iso.ext
  rfl

end CategoryTheory.Comonad

end
