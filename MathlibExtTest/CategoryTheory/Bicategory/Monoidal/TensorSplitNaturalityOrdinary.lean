/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Monoidal.TensorSplitNaturality

/-!
# Ordinary clients of the canonical tensor splitters

The splitter comparisons retain their original weak unitors and tensor
compositor. Joint forward and inverse naturality use arbitrary two-cells.
-/

namespace CategoryTheory.Bicategory.Monoidal.TensorSplitOrdinaryTests

open Category Bicategory Pseudofunctor MonoidalBicategoryStruct

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]
  [MonoidalBicategoryStruct.{w, v, u} M] {x y a b : M}

example (f : x ⟶ y) (g : a ⟶ b) : tn f g ≅ wl x g ≫ wr f b :=
  splitTensorPairLeft f g

example (f : x ⟶ y) (g : a ⟶ b) : tn f g ≅ wr f a ≫ wl y g :=
  splitTensorPairRight f g

example (f : x ⟶ y) (g : a ⟶ b) :
    splitTensorPairLeft f g =
      tensor.map₂Iso ((λ_ f).symm.prod (ρ_ g).symm) ≪≫
        tensor.mapComp (a := (x, a)) (b := (x, b)) (c := (y, b))
          (𝟙 x, g) (f, 𝟙 b) := rfl

example (f : x ⟶ y) (g : a ⟶ b) :
    splitTensorPairRight f g =
      tensor.map₂Iso ((ρ_ f).symm.prod (λ_ g).symm) ≪≫
        tensor.mapComp (a := (x, a)) (b := (y, a)) (c := (y, b))
          (f, 𝟙 a) (𝟙 y, g) := rfl

example {f f' : x ⟶ y} {g g' : a ⟶ b} (h : f ≅ f') (k : g ≅ g') :
    tensor.map₂Iso (h.prod k) ≪≫ splitTensorPairLeft f' g' =
      splitTensorPairLeft f g ≪≫
        twoFactorComparisonIso
          (tensor.map₂Iso ((Iso.refl (𝟙 x)).prod k))
          (tensor.map₂Iso (h.prod (Iso.refl (𝟙 b)))) :=
  splitTensorPairLeft_naturality h k

example {f f' : x ⟶ y} {g g' : a ⟶ b} (h : f ≅ f') (k : g ≅ g') :
    tensor.map₂Iso (h.prod k) ≪≫ splitTensorPairRight f' g' =
      splitTensorPairRight f g ≪≫
        twoFactorComparisonIso
          (tensor.map₂Iso (h.prod (Iso.refl (𝟙 a))))
          (tensor.map₂Iso ((Iso.refl (𝟙 y)).prod k)) :=
  splitTensorPairRight_naturality h k

example (f : x ⟶ y) (g : a ⟶ b) :
    (tensorPairRightFunctor (M := M)).obj (f, g) = wr f a ≫ wl y g :=
  tensorPairRightFunctor_obj f g

example {f f' : x ⟶ y} {g g' : a ⟶ b} (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) =
      tensor.map₂ (η, 𝟙 (𝟙 a)) ▷ wl y g ≫
        wr f' a ◁ tensor.map₂ (𝟙 (𝟙 y), θ) :=
  tensorPairRightFunctor_map η θ

example (f : x ⟶ y) (g : a ⟶ b) :
    (splitTensorPairRightNatIso (M := M)).app (f, g) = splitTensorPairRight f g :=
  splitTensorPairRightNatIso_component f g

example (f : x ⟶ y) (g : a ⟶ b) :
    ((splitTensorPairRightNatIso (M := M)).app (f, g)).inv =
      (splitTensorPairRight f g).inv :=
  congrArg Iso.inv (splitTensorPairRightNatIso_component f g)

example {f f' : x ⟶ y} {g g' : a ⟶ b} (η : f ⟶ f') (θ : g ⟶ g') :
    tensor.map₂ (η, θ) ≫ (splitTensorPairRight f' g').hom =
      (splitTensorPairRight f g).hom ≫
        (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) :=
  splitTensorPairRight_twoCell_naturality η θ

example {f f' : x ⟶ y} {g g' : a ⟶ b} (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorPairRightFunctor (M := M)).map (CategoryTheory.Prod.mkHom η θ) ≫
        (splitTensorPairRight f' g').inv =
      (splitTensorPairRight f g).inv ≫ tensor.map₂ (η, θ) :=
  splitTensorPairRight_twoCell_inverse_naturality η θ

#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairLeft
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairRight
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairLeft_naturality
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairRight_naturality
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairRightNatIso
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairRight_twoCell_naturality
#print axioms CategoryTheory.Bicategory.Monoidal.splitTensorPairRight_twoCell_inverse_naturality

end CategoryTheory.Bicategory.Monoidal.TensorSplitOrdinaryTests
