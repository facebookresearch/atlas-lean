/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Monoidal
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorNaturality
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Tensor pair splitters and their full naturality

Split the original simultaneous tensor map into its two fixed-factor
maps using the original weak unitors and tensor compositor. Both
invertible comparison squares and arbitrary two-cell naturality retain
those same maps. These constructions use only a monoidal bicategory
Struct and the generic pseudofunctor and bicategory APIs.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Monoidal

open CategoryTheory Category Bicategory Pseudofunctor
open MonoidalBicategoryStruct

section Splitters

universe wB vB uB

variable {B : Type uB} [Bicategory.{wB, vB} B]
  [MonoidalBicategoryStruct.{wB, vB, uB} B]

/-- The original tensor pair splits through its left fixed-factor map. -/
def splitTensorPairLeft {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    tn f g ≅ wl a g ≫ wr f b' :=
  tensor.map₂Iso ((λ_ f).symm.prod (ρ_ g).symm) ≪≫
    tensor.mapComp (a := (a, b)) (b := (a, b')) (c := (a', b')) (𝟙 a, g) (f, 𝟙 b')

/-- The original tensor pair splits through its right fixed-factor map. -/
def splitTensorPairRight {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    tn f g ≅ wr f b ≫ wl a' g :=
  tensor.map₂Iso ((ρ_ f).symm.prod (λ_ g).symm) ≪≫
    tensor.mapComp (a := (a, b)) (b := (a', b)) (c := (a', b')) (f, 𝟙 b) (𝟙 a', g)

end Splitters

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]
  [MonoidalBicategoryStruct.{w, v, u} M] {x y a b : M}

/-- Both arbitrary original comparison Isos pass through the complete original splitter. -/
theorem splitTensorPairLeft_naturality {f f' : x ⟶ y} {g g' : a ⟶ b}
    (h : f ≅ f') (k : g ≅ g') :
    tensor.map₂Iso (h.prod k) ≪≫ splitTensorPairLeft f' g' =
      splitTensorPairLeft f g ≪≫
        twoFactorComparisonIso
          (tensor.map₂Iso ((Iso.refl (𝟙 x)).prod k))
          (tensor.map₂Iso (h.prod (Iso.refl (𝟙 b)))) := by
  let K : (M × M) ⥤ᵖ M := tensor
  let p : (x, a) ⟶ (y, b) := (f, g)
  let p' : (x, a) ⟶ (y, b) := (f', g')
  let u : (x, a) ⟶ (x, b) := (𝟙 x, g)
  let u' : (x, a) ⟶ (x, b) := (𝟙 x, g')
  let v : (x, b) ⟶ (y, b) := (f, 𝟙 b)
  let v' : (x, b) ⟶ (y, b) := (f', 𝟙 b)
  let d : p ≅ p' := h.prod k
  let iu : u ≅ u' := (Iso.refl (𝟙 x)).prod k
  let iv : v ≅ v' := h.prod (Iso.refl (𝟙 b))
  let m : p ≅ u ≫ v := (λ_ f).symm.prod (ρ_ g).symm
  let m' : p' ≅ u' ≫ v' := (λ_ f').symm.prod (ρ_ g').symm
  let C := twoFactorComparisonIso iu iv
  have hmIso : d ≪≫ m' = m ≪≫ C := by
    apply Iso.ext
    apply Prod.ext
    · change h.hom ≫ (λ_ f').inv =
        (λ_ f).inv ≫ ((𝟙 (𝟙 x) ▷ f) ≫ (𝟙 x ◁ h.hom))
      simp only [id_whiskerRight, Category.id_comp]
      exact leftUnitor_inv_naturality h.hom
    · change k.hom ≫ (ρ_ g').inv =
        (ρ_ g).inv ≫ ((k.hom ▷ 𝟙 b) ≫ (g' ◁ 𝟙 (𝟙 b)))
      simp only [whiskerLeft_id, Category.comp_id]
      exact rightUnitor_inv_naturality k.hom
  have hm : K.map₂ d.hom ≫ K.map₂ m'.hom = K.map₂ m.hom ≫ K.map₂ C.hom := by
    rw [← K.map₂_comp, ← K.map₂_comp]
    exact congrArg (fun z : p ⟶ u' ≫ v' => K.map₂ z) (congrArg Iso.hom hmIso)
  let D := twoFactorComparisonIso (K.map₂Iso iu) (K.map₂Iso iv)
  have hc : K.map₂ C.hom ≫ (K.mapComp u' v').hom =
      (K.mapComp u v).hom ≫ D.hom :=
    congrArg Iso.hom (Pseudofunctor.mapComp_iso_naturality K iu iv)
  apply Iso.ext
  change K.map₂ d.hom ≫ (K.map₂ m'.hom ≫ (K.mapComp u' v').hom) =
    (K.map₂ m.hom ≫ (K.mapComp u v).hom) ≫ D.hom
  calc
    _ = (K.map₂ m.hom ≫ K.map₂ C.hom) ≫ (K.mapComp u' v').hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ (K.mapComp u' v').hom) hm)
    _ = K.map₂ m.hom ≫ ((K.mapComp u v).hom ≫ D.hom) :=
      (Category.assoc _ _ _).trans (congrArg (fun z => K.map₂ m.hom ≫ z) hc)
    _ = _ := (Category.assoc _ _ _).symm

/-- Both original slot Isos preserve the actual right splitter and its original unitors. -/
theorem splitTensorPairRight_naturality {f f' : x ⟶ y} {g g' : a ⟶ b}
    (h : f ≅ f') (k : g ≅ g') :
    tensor.map₂Iso (h.prod k) ≪≫ splitTensorPairRight f' g' =
      splitTensorPairRight f g ≪≫
        twoFactorComparisonIso
          (tensor.map₂Iso (h.prod (Iso.refl (𝟙 a))))
          (tensor.map₂Iso ((Iso.refl (𝟙 y)).prod k)) := by
  let K : (M × M) ⥤ᵖ M := tensor
  let p : (x, a) ⟶ (y, b) := (f, g)
  let p' : (x, a) ⟶ (y, b) := (f', g')
  let u : (x, a) ⟶ (y, a) := (f, 𝟙 a)
  let u' : (x, a) ⟶ (y, a) := (f', 𝟙 a)
  let v : (y, a) ⟶ (y, b) := (𝟙 y, g)
  let v' : (y, a) ⟶ (y, b) := (𝟙 y, g')
  let d : p ≅ p' := h.prod k
  let iu : u ≅ u' := h.prod (Iso.refl (𝟙 a))
  let iv : v ≅ v' := (Iso.refl (𝟙 y)).prod k
  let m : p ≅ u ≫ v := (ρ_ f).symm.prod (λ_ g).symm
  let m' : p' ≅ u' ≫ v' := (ρ_ f').symm.prod (λ_ g').symm
  let C := twoFactorComparisonIso iu iv
  have hmIso : d ≪≫ m' = m ≪≫ C := by
    apply Iso.ext
    apply Prod.ext
    · change h.hom ≫ (ρ_ f').inv =
        (ρ_ f).inv ≫ ((h.hom ▷ 𝟙 y) ≫ (f' ◁ 𝟙 (𝟙 y)))
      simp only [whiskerLeft_id, Category.comp_id]
      exact rightUnitor_inv_naturality h.hom
    · change k.hom ≫ (λ_ g').inv =
        (λ_ g).inv ≫ ((𝟙 (𝟙 a) ▷ g) ≫ (𝟙 a ◁ k.hom))
      simp only [id_whiskerRight, Category.id_comp]
      exact leftUnitor_inv_naturality k.hom
  have hm : K.map₂ d.hom ≫ K.map₂ m'.hom = K.map₂ m.hom ≫ K.map₂ C.hom := by
    rw [← K.map₂_comp, ← K.map₂_comp]
    exact congrArg (fun q : p ⟶ u' ≫ v' => K.map₂ q) (congrArg Iso.hom hmIso)
  let D := twoFactorComparisonIso (K.map₂Iso iu) (K.map₂Iso iv)
  have hc : K.map₂ C.hom ≫ (K.mapComp u' v').hom =
      (K.mapComp u v).hom ≫ D.hom :=
    congrArg Iso.hom (Pseudofunctor.mapComp_iso_naturality K iu iv)
  apply Iso.ext
  change K.map₂ d.hom ≫ (K.map₂ m'.hom ≫ (K.mapComp u' v').hom) =
    (K.map₂ m.hom ≫ (K.mapComp u v).hom) ≫ D.hom
  calc
    _ = (K.map₂ m.hom ≫ K.map₂ C.hom) ≫ (K.mapComp u' v').hom :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun q => q ≫ (K.mapComp u' v').hom) hm)
    _ = K.map₂ m.hom ≫ ((K.mapComp u v).hom ≫ D.hom) :=
      (Category.assoc _ _ _).trans (congrArg (fun q => K.map₂ m.hom ≫ q) hc)
    _ = _ := (Category.assoc _ _ _).symm

/-- Its whole hom is the exact original rho/lambda inverse and tensor compositor. -/
theorem splitTensorPairRight_hom (f : x ⟶ y) (g : a ⟶ b) :
    (splitTensorPairRight f g).hom =
      tensor.map₂ (a := (x, a)) (b := (y, b))
        (f := ((f, g) : (x, a) ⟶ (y, b)))
        (g := ((f ≫ 𝟙 y, 𝟙 a ≫ g) : (x, a) ⟶ (y, b)))
        (((ρ_ f).symm.prod (λ_ g).symm :
          ((f, g) : (x, a) ⟶ (y, b)) ≅
            ((f ≫ 𝟙 y, 𝟙 a ≫ g) : (x, a) ⟶ (y, b))).hom) ≫
        (tensor.mapComp (a := (x, a)) (b := (y, a)) (c := (y, b))
          ((f, 𝟙 a) : (x, a) ⟶ (y, a)) ((𝟙 y, g) : (y, a) ⟶ (y, b))).hom := rfl

/-- Joint ordinary compositor naturality from the two original oplax naturality laws. -/
public def tensorCompositorJointNatIso (K : (M × M) ⥤ᵖ M) (p q r : M × M) :
    Functor.uncurry.obj (Bicategory.precomposing p q r) ⋙
        K.toPrelaxFunctor.mapFunctor p r ≅
      (K.toPrelaxFunctor.mapFunctor p q).prod (K.toPrelaxFunctor.mapFunctor q r) ⋙
        Functor.uncurry.obj (Bicategory.precomposing (K.obj p) (K.obj q) (K.obj r)) :=
  NatIso.ofComponents (fun fg => K.mapComp fg.1 fg.2) (by
    intro fg fg' η
    change K.map₂ (η.1 ▷ fg.2 ≫ fg'.1 ◁ η.2) ≫ (K.mapComp fg'.1 fg'.2).hom =
      (K.mapComp fg.1 fg.2).hom ≫
        (K.map₂ η.1 ▷ K.map fg.2 ≫ K.map fg'.1 ◁ K.map₂ η.2)
    rw [K.map₂_comp]
    have hr : K.map₂ (fg'.1 ◁ η.2) ≫ (K.mapComp fg'.1 fg'.2).hom =
        (K.mapComp fg'.1 fg.2).hom ≫ K.map fg'.1 ◁ K.map₂ η.2 :=
      K.toOplax.mapComp_naturality_right fg'.1 η.2
    have hl : K.map₂ (η.1 ▷ fg.2) ≫ (K.mapComp fg'.1 fg.2).hom =
        (K.mapComp fg.1 fg.2).hom ≫ K.map₂ η.1 ▷ K.map fg.2 :=
      K.toOplax.mapComp_naturality_left η.1 fg.2
    calc
      _ = K.map₂ (η.1 ▷ fg.2) ≫
          (K.map₂ (fg'.1 ◁ η.2) ≫ (K.mapComp fg'.1 fg'.2).hom) := Category.assoc _ _ _
      _ = K.map₂ (η.1 ▷ fg.2) ≫
          ((K.mapComp fg'.1 fg.2).hom ≫ K.map fg'.1 ◁ K.map₂ η.2) :=
        congrArg (fun z => K.map₂ (η.1 ▷ fg.2) ≫ z) hr
      _ = (K.map₂ (η.1 ▷ fg.2) ≫ (K.mapComp fg'.1 fg.2).hom) ≫
          K.map fg'.1 ◁ K.map₂ η.2 := (Category.assoc _ _ _).symm
      _ = ((K.mapComp fg.1 fg.2).hom ≫ K.map₂ η.1 ▷ K.map fg.2) ≫
          K.map fg'.1 ◁ K.map₂ η.2 :=
        congrArg (fun z => z ≫ K.map fg'.1 ◁ K.map₂ η.2) hl
      _ = _ := Category.assoc _ _ _)

/-- The two native section hom functors select the original first and second tensor stages. -/
public def tensorRightSplitInputFunctor :
    ((x ⟶ y) × (a ⟶ b)) ⥤
      (((x, a) ⟶ (y, a)) × ((y, a) ⟶ (y, b))) :=
  ((Bicategory.Prod.sectL M a).toPseudofunctor.toPrelaxFunctor.mapFunctor x y).prod
    ((Bicategory.Prod.sectR y M).toPseudofunctor.toPrelaxFunctor.mapFunctor a b)

/-- The original two-stage target is an ordinary functor on both original hom categories. -/
def tensorPairRightFunctor : ((x ⟶ y) × (a ⟶ b)) ⥤ (ten x a ⟶ ten y b) :=
  tensorRightSplitInputFunctor ⋙
    ((tensor (M := M)).toPrelaxFunctor.mapFunctor (x, a) (y, a)).prod
      ((tensor (M := M)).toPrelaxFunctor.mapFunctor (y, a) (y, b)) ⋙
    Functor.uncurry.obj (Bicategory.precomposing (ten x a) (ten y a) (ten y b))

/-- Literal object readback keeps the same original right split word. -/
theorem tensorPairRightFunctor_obj (f : x ⟶ y) (g : a ⟶ b) :
    (tensorPairRightFunctor (M := M)).obj (f, g) = wr f a ≫ wl y g := rfl

/-- Every original two-cell remains in the native horizontal composition of its two images. -/
theorem tensorPairRightFunctor_map {f f' : x ⟶ y} {g g' : a ⟶ b}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) =
      tensor.map₂ (η, 𝟙 (𝟙 a)) ▷ wl y g ≫
        wr f' a ◁ tensor.map₂ (𝟙 (𝟙 y), θ) := rfl

/-- The existing whole tensor splitter is a joint natural Iso on all original two-cells. -/
def splitTensorPairRightNatIso :
    (tensor (M := M)).toPrelaxFunctor.mapFunctor (x, a) (y, b) ≅
      tensorPairRightFunctor (M := M) := by
  let K : (M × M) ⥤ᵖ M := tensor
  let H := tensorRightSplitInputFunctor (M := M) (x := x) (y := y) (a := a) (b := b)
  let U : 𝟭 ((x ⟶ y) × (a ⟶ b)) ≅
      H ⋙ Functor.uncurry.obj (Bicategory.precomposing (x, a) (y, a) (y, b)) :=
    NatIso.ofComponents (fun fg => (ρ_ fg.1).symm.prod (λ_ fg.2).symm) (by
      intro fg fg' η
      apply Prod.ext
      · change η.1 ≫ (ρ_ fg'.1).inv =
          (ρ_ fg.1).inv ≫ ((η.1 ▷ 𝟙 y) ≫ fg'.1 ◁ 𝟙 (𝟙 y))
        simp only [Bicategory.whiskerLeft_id, Category.comp_id]
        exact Bicategory.rightUnitor_inv_naturality η.1
      · change η.2 ≫ (λ_ fg'.2).inv =
          (λ_ fg.2).inv ≫ ((𝟙 (𝟙 a) ▷ fg.2) ≫ 𝟙 a ◁ η.2)
        simp only [Bicategory.id_whiskerRight, Category.id_comp]
        exact Bicategory.leftUnitor_inv_naturality η.2)
  exact Functor.isoWhiskerRight U (K.toPrelaxFunctor.mapFunctor (x, a) (y, b)) ≪≫
    Functor.isoWhiskerLeft H (tensorCompositorJointNatIso K (x, a) (y, a) (y, b))

/-- The natural Iso has the EXACT existing whole splitter component, including its inverse. -/
theorem splitTensorPairRightNatIso_component (f : x ⟶ y) (g : a ⟶ b) :
    (splitTensorPairRightNatIso (M := M)).app (f, g) = splitTensorPairRight f g := by
  apply Iso.ext
  rfl

/-- Joint naturality uses every original two-cell without an invertibility restriction. -/
theorem splitTensorPairRight_twoCell_naturality {f f' : x ⟶ y} {g g' : a ⟶ b}
    (η : f ⟶ f') (θ : g ⟶ g') :
    tensor.map₂ (η, θ) ≫ (splitTensorPairRight f' g').hom =
      (splitTensorPairRight f g).hom ≫
        (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) := by
  rw [← splitTensorPairRightNatIso_component f g,
    ← splitTensorPairRightNatIso_component f' g']
  exact (splitTensorPairRightNatIso (M := M)).hom.naturality
    (CategoryTheory.Prod.mkHom η θ)

/-- The independent inverse naturality square retains the same two original comparison maps. -/
theorem splitTensorPairRight_twoCell_inverse_naturality {f f' : x ⟶ y} {g g' : a ⟶ b}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) ≫
        (splitTensorPairRight f' g').inv =
      (splitTensorPairRight f g).inv ≫ tensor.map₂ (η, θ) := by
  rw [← splitTensorPairRightNatIso_component f g,
    ← splitTensorPairRightNatIso_component f' g']
  exact (splitTensorPairRightNatIso (M := M)).inv.naturality
    (CategoryTheory.Prod.mkHom η θ)

end CategoryTheory.Bicategory.Monoidal
