/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp

/-! Whole identity and product-Iso comparisons for reversed structural composition. -/

@[expose] public section

namespace CategoryTheory.TriDual.Op

open Category Bicategory TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- The complete reversed composition identity Iso is the original one at swapped objects. -/
theorem mapId_op {a b c : Op B} (X : a ⟶ b) (m : b ⟶ c) :
    (TricategoryStruct.comp' (B := Op B)).mapId (X, m) =
      (TricategoryStruct.comp' (B := B)).mapId (m, X) := by
  let C := TricategoryStruct.comp' (B := B)
    (a := TriDual.Op.unop c) (b := TriDual.Op.unop b) (c := TriDual.Op.unop a)
  apply Iso.ext
  change C.map₂ (𝟙 (𝟙 (m, X))) ≫ (C.mapId (m, X)).hom = (C.mapId (m, X)).hom
  simp only [PrelaxFunctor.map₂_id, Category.id_comp]

end CategoryTheory.TriDual.Op

#print axioms CategoryTheory.TriDual.Op.mapId_op

namespace CategoryTheory.TricategoryStruct

open Category Bicategory Pseudofunctor

universe x w v u

variable {T : Type u} [S : TricategoryStruct.{x, w, v, u} T]
variable {a b c : T}

/-- The actual Op composition map₂Iso is the source map₂Iso with precisely swapped input Isos. -/
theorem map₂Iso_op {f₀ f₁ : a ⟶ b} {g₀ g₁ : b ⟶ c}
    {eta eta' : f₀ ⟶ f₁} {theta theta' : g₀ ⟶ g₁}
    (E : eta ≅ eta') (F : theta ≅ theta') :
    (@TricategoryStruct.comp' (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a)).map₂Iso
        (a := (g₀, f₀)) (b := (g₁, f₁))
        (f := (theta, eta)) (g := (theta', eta')) (F.prod E) =
      (@TricategoryStruct.comp' T S a b c).map₂Iso
        (a := (f₀, g₀)) (b := (f₁, g₁))
        (f := (eta, theta)) (g := (eta', theta')) (E.prod F) := by
  let swapPf := (Bicategory.Prod.swap (b ⟶ c) (a ⟶
    b)).toStrictlyUnitaryPseudofunctor.toPseudofunctor
  let C := @TricategoryStruct.comp' T S a b c
  have hSwap : swapPf.map₂Iso (a := (g₀, f₀)) (b := (g₁, f₁))
      (f := (theta, eta)) (g := (theta', eta')) (F.prod E) = E.prod F := by
    apply Iso.ext
    rfl
  change C.map₂Iso (a := (f₀, g₀)) (b := (f₁, g₁))
      (f := (eta, theta)) (g := (eta', theta'))
      (swapPf.map₂Iso (a := (g₀, f₀)) (b := (g₁, f₁))
        (f := (theta, eta)) (g := (theta', eta')) (F.prod E)) =
    C.map₂Iso (a := (f₀, g₀)) (b := (f₁, g₁))
      (f := (eta, theta)) (g := (eta', theta')) (E.prod F)
  exact congrArg (fun I : (eta, theta) ≅ (eta', theta') =>
    C.map₂Iso (a := (f₀, g₀)) (b := (f₁, g₁))
      (f := (eta, theta)) (g := (eta', theta')) I) hSwap

end CategoryTheory.TricategoryStruct

#print axioms CategoryTheory.TricategoryStruct.map₂Iso_op
