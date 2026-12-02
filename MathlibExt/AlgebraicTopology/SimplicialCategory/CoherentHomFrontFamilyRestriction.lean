/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomFrontFamily

/-!
# Constant front restrictions of compatible families

For a compatible last-interval family in C, an enriched functor into the associated coherent
simplex whose objects all lie in the front ordinal has constant composite at x. The Hom
statement includes the equality transports identifying its endpoint objects with x.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomFrontFamilyRestriction
open SimplicialEnrichment HomFrontFamily
variable {C A : Carrier.{u}} {n : ℕ} (x y : C) (family : Family x y n)

/-- Changing interval endpoint labels by equalities commutes with the family Hom map and its target
transports.
-/
theorem homMap_reindex {a a' b b' : Fin (n + 2)} (ha : a = a') (hb : b = b') :
    homMap x y family a b ≫ eqToHom (congrArg₂ (fun a b : Fin (n + 2) =>
      (HomFrontFamily.object x y a ⟶[SSet.{u}] HomFrontFamily.object x y b)) ha hb) =
      eqToHom (congrArg₂ (fun a b : Fin (n + 2) => nerve (SimplicialThickening.Path (ULift.up.{u} a)
        (ULift.up.{u} b))) ha hb) ≫
        homMap x y family a' b' := by
  subst a'
  subst b'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- If every object of F lands in the front ordinal, its composite family Hom map factors through
the enriched identity of x.
-/
theorem hom_constant (F : A ⟶ coherentSimplex.{u} ⦋n + 1⦌)
    (i : A → Fin (n + 1)) (hi : ∀ a, (F.obj a).as.down = (i a).castSucc) (a b : A) :
    F.map a b ≫ homMap x y family (F.obj a).as.down (F.obj b).as.down ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b)
        ((congrArg (HomFrontFamily.object x y) (hi a)).trans (object_front x y (i a)))
        ((congrArg (HomFrontFamily.object x y) (hi b)).trans (object_front x y (i b)))) =
      CartesianMonoidalCategory.toUnit (a ⟶[SSet.{u}] b) ≫ eId SSet.{u} x := by
  let U := F.map a b
  let V := homMap x y family (F.obj a).as.down (F.obj b).as.down
  let e₀ := eqToHom (congrArg₂ (fun a b : Fin (n + 2) =>
    (HomFrontFamily.object x y a ⟶[SSet.{u}] HomFrontFamily.object x y b)) (hi a) (hi b))
  let e₁ := eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) (object_front x y (i
    a)) (object_front x y (i b)))
  let Q := eqToHom (congrArg₂ (fun a b : Fin (n + 2) => nerve (SimplicialThickening.Path
    (ULift.up.{u} a)
    (ULift.up.{u} b))) (hi a) (hi b))
  let M := homMap x y family (i a).castSucc (i b).castSucc
  have hE : eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b)
        ((congrArg (HomFrontFamily.object x y) (hi a)).trans (object_front x y (i a)))
        ((congrArg (HomFrontFamily.object x y) (hi b)).trans (object_front x y (i b)))) = e₀ ≫ e₁ :=
          (eqToHom_trans _ _).symm
  have hV : V ≫ e₀ = Q ≫ M := homMap_reindex x y family (hi a) (hi b)
  have hM : M ≫ e₁ = CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x :=
    homMap_front x y family (i a) (i b)
  have hs₀ : U ≫ (V ≫ _) = U ≫ (V ≫ (e₀ ≫ e₁)) := congrArg (fun g => U ≫ (V ≫ g)) hE
  have hs₁ : U ≫ (V ≫ (e₀ ≫ e₁)) = U ≫ ((V ≫ e₀) ≫ e₁) :=
    congrArg (fun g => U ≫ g) (Category.assoc V e₀ e₁).symm
  have hs₂ : U ≫ ((V ≫ e₀) ≫ e₁) = U ≫ ((Q ≫ M) ≫ e₁) := congrArg (fun g => U ≫ (g ≫ e₁)) hV
  have hs₃ : U ≫ ((Q ≫ M) ≫ e₁) = U ≫ (Q ≫ (M ≫ e₁)) := congrArg (fun g =>
    U ≫ g) (Category.assoc Q M e₁)
  have hs₄ : U ≫ (Q ≫ (M ≫ e₁)) = U ≫ (Q ≫ (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x)) :=
    congrArg (fun g => U ≫ (Q ≫ g)) hM
  have hU : U ≫ Q ≫ CartesianMonoidalCategory.toUnit _ =
      CartesianMonoidalCategory.toUnit (a ⟶[SSet.{u}] b) := by
    ext q p
    rfl
  have hs₅ : U ≫ (Q ≫ (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x)) =
      CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x :=
    (congrArg (fun g => U ≫ g) (Category.assoc Q _ _).symm).trans
      ((Category.assoc U _ _).symm.trans (congrArg (fun g => g ≫ eId SSet.{u} x) hU))
  exact hs₀.trans (hs₁.trans (hs₂.trans (hs₃.trans (hs₄.trans hs₅))))

/-- If every vertex of a coherent-simplex functor F lands in the front ordinal, its composite with
the family simplex is constant at x.
-/
theorem front (m : SimplexCategory) (F : coherentSimplex.{u} m ⟶ coherentSimplex.{u} ⦋n + 1⦌)
    (i : coherentSimplex.{u} m → Fin (n + 1)) (hi : ∀ a, (F.obj a).as.down = (i a).castSucc) :
    F ≫ simplex x y family = constantSimplex C m x := by
  refine EnrichedFunctor.ext SSet.{u}
    (fun a => (congrArg (HomFrontFamily.object x y) (hi a)).trans (object_front x y (i a))) ?_
  intro a b
  exact hom_constant x y family F i hi a b


end CategoryTheory.CoherentRealization.HomFrontFamilyRestriction
