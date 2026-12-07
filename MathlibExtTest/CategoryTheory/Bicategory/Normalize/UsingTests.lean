/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
/-!
# Normalize.UsingTests — regression for `bicat_normalize using`

Examples for pseudofunctor right-whiskering naturality, compositional
rewriting, and whiskered contexts. The right-whiskering examples use `rwNat`
and the strong transformation laws `naturality_naturality`, `naturality_id`,
and `naturality_comp`. The refusal cases test composite naturality and
irrelevant reflexive hypotheses.
-/

namespace CategoryTheory.Normalize.UsingTests

open CategoryTheory Bicategory CategoryTheory.Normalize
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {B : Type u₂} [Bicategory.{w₂, v₂} B]
variable {C : Type u₃} [Bicategory.{w₃, v₃} C]
variable {F G : A ⥤ᵖ B} (η : F ⟶ G) (H : B ⥤ᵖ C)

/-! ## 1. Right-whiskering naturality law -/

set_option maxHeartbeats 2000000 in
-- right-whiskering naturality expands pseudofunctor constraints
theorem wr_nat {a b : A} {f g : a ⟶ b} (θ : f ⟶ g) :
    H.map₂ (F.map₂ θ) ▷ H.map (η.app b) ≫ (rwNat η H g).hom =
      (rwNat η H f).hom ≫ H.map (η.app a) ◁ H.map₂ (G.map₂ θ) := by
  have key := η.naturality_naturality θ
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom']
  bicat_normalize using key

/-! ## 2. Right-whiskering identity law -/

set_option maxHeartbeats 2000000 in
-- identity law needs extra heartbeats for coherence search
theorem wr_id (a : A) :
    (rwNat η H (𝟙 a)).hom ≫
        H.map (η.app a) ◁ (H.map₂ (G.mapId a).hom ≫ (H.mapId (G.obj a)).hom) =
      (H.map₂ (F.mapId a).hom ≫ (H.mapId (F.obj a)).hom) ▷ H.map (η.app a) ≫
        (λ_ (H.map (η.app a))).hom ≫ (ρ_ (H.map (η.app a))).inv := by
  have key : (η.naturality (𝟙 a)).hom ≫ (η.app a ◁ (G.mapId a).hom) ≫
      (ρ_ (η.app a)).hom = ((F.mapId a).hom ▷ η.app a) ≫ (λ_ (η.app a)).hom := by
    rw [← Category.assoc, η.naturality_id a]
    simp
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom']
  bicat_normalize using key

/-! ## 3. Structural refusal for composite naturality -/

/--
error: bicat_normalize using: no lifting of the hypothesis matched a run of the goal, or the residue did not close. Run `normalize_audit` on the goal, and check that the hypothesis is an equation of 2-cells in a bicategory reachable from the goal by `map₂`.
-/
#guard_msgs in
example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (rwNat η H (f ≫ g)).hom ≫
        H.map (η.app a) ◁ (H.map₂ (G.mapComp f g).hom ≫
          (H.mapComp (G.map f) (G.map g)).hom) =
      (H.map₂ (F.mapComp f g).hom ≫ (H.mapComp (F.map f) (F.map g)).hom) ▷
        H.map (η.app c) ≫ (α_ _ _ _).hom ≫ H.map (F.map f) ◁ (rwNat η H g).hom ≫
        (α_ _ _ _).inv ≫ (rwNat η H f).hom ▷ H.map (G.map g) ≫ (α_ _ _ _).hom := by
  simp only [rwNat, Iso.trans_hom, Iso.symm_hom, map₂Iso_hom']
  bicat_normalize using (η.naturality_comp f g)

/-! ## 4. Soundness controls -/

/--
error: bicat_normalize using: no lifting of the hypothesis matched a run of the goal, or the residue did not close. Run `normalize_audit` on the goal, and check that the hypothesis is an equation of 2-cells in a bicategory reachable from the goal by `map₂`.
-/
#guard_msgs in
example {a b : A} {f g : a ⟶ b} (x y : f ⟶ g) (key : x = x) : x = y := by
  bicat_normalize using key

/--
error: bicat_normalize using: no lifting of the hypothesis matched a run of the goal, or the residue did not close. Run `normalize_audit` on the goal, and check that the hypothesis is an equation of 2-cells in a bicategory reachable from the goal by `map₂`.
-/
#guard_msgs in
example {a b : A} {f g h : a ⟶ b} (x : f ⟶ g) (y z : g ⟶ h) (key : y = y) :
    x ≫ y = x ≫ z := by
  bicat_normalize using key

/-! ## 5. Compositional rewriting -/

example {a b : A} {f g h : a ⟶ b}
    (x x' : f ⟶ g) (y y' : g ⟶ h) (hx : x = x') (hy : y = y') :
    x ≫ y = x' ≫ y' := by
  bicat_rewrite using hx
  bicat_normalize using hy

/-! ## 6. Whiskered context -/

example {a b c d : A} (k : a ⟶ b) {f g : b ⟶ c} (l : c ⟶ d)
    (x x' : f ⟶ g) (hx : x = x') :
    (k ◁ x) ▷ l = (k ◁ x') ▷ l := by
  bicat_normalize using hx

end CategoryTheory.Normalize.UsingTests
