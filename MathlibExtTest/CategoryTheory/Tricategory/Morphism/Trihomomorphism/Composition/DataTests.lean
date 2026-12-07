/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author : @toskua, Avocado
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Data

/-!
# Trihomomorphism composition data tests

Generic compile-time consumers pinning `TrihomData.comp` projections,
orientation of composite `χ` and `ι`, inverse component types,
underlying graph composite, and local pseudofunctor projections,
on arbitrary tricategories.
-/

namespace CategoryTheory.Tricategory.TrihomData.CompTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
variable {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]
variable (F : TrihomData S T) (G : TrihomData T U)
variable {a b c : S} (f : a ⟶ b) (g : b ⟶ c)

/-! ## Projections obj map₁ map₂ map₃ -/

example : (TrihomData.comp F G).obj a = G.obj (F.obj a) := by
  exact TrihomData.comp_obj F G a

example : (TrihomData.comp F G).map₁ f = G.map₁ (F.map₁ f) := by
  exact TrihomData.comp_map₁ F G f

example {a b : S} {f g : a ⟶ b} (η : f ⟶ g) :
    (TrihomData.comp F G).map₂ η = G.map₂ (F.map₂ η) := by
  exact TrihomData.comp_map₂ F G η

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    (TrihomData.comp F G).map₃ Γ = G.map₃ (F.map₃ Γ) := by
  exact TrihomData.comp_map₃ F G Γ

/-! ## Underlying graph composite -/

example : (TrihomData.comp F G).toGraphHom = F.toGraphHom.comp G.toGraphHom := by
  exact TrihomData.comp_toGraphHom F G

example (a b : S) :
    (TrihomData.comp F G).homPf a b =
      (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b)) := by
  exact TrihomData.comp_homPf F G a b

/-! ## compChi orientation G.chiApp (F f) (F g) ≫ G.map₂ (F.chiApp f g) -/

example : (TrihomData.comp F G).chiApp f g =
    G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g) := by
  exact TrihomData.comp_chiApp F G f g

example : ((TrihomData.comp F G).chi a b c).inv.app (f, g) =
    G.map₂ ((F.chi a b c).inv.app (f, g)) ≫
      (G.chi (F.obj a) (F.obj b) (F.obj c)).inv.app (F.map₁ f, F.map₁ g) := by
  exact TrihomData.comp_chiInv F G f g

/-! ## compIota orientation G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a) -/

example (a : S) : (TrihomData.comp F G).iotaApp a =
    G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a) := by
  exact TrihomData.comp_iotaApp F G a

example (a : S) : ((TrihomData.comp F G).iota a).inv =
    G.map₂ ((F.iota a).inv) ≫ (G.iota (F.obj a)).inv := by
  exact TrihomData.comp_iotaInv F G a

/-! ## chi equivalence construction uses prodMap coherence and whiskering -/

example (a b c : S) :
    (TrihomData.comp F G).chi a b c =
      TrihomData.compChi F G a b c := by
  exact TrihomData.comp_chi F G a b c

/-! ## iota equivalence construction uses trans and whiskerRight -/

example (a : S) :
    (TrihomData.comp F G).iota a = TrihomData.compIota F G a := by
  exact TrihomData.comp_iota F G a

end CategoryTheory.Tricategory.TrihomData.CompTests
