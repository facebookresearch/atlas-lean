/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Mod.Functor

/-!
Consumer checks for transport of monoid actions: the image action along a lax monoidal functor,
equivariance of image arrows, and the round trip of pulling an image action back along a fully
faithful monoidal functor. The two categories have independent universes and are not Cartesian.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj ModObj CategoryTheory.Obj

universe v₁ v₂ u₁ u₂

namespace ModFunctorTest

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

example (F : C ⥤ D) [F.LaxMonoidal] (R X : C) [MonObj R] [ModObj R X] :
    (Functor.mapModObj F R X).smul = Functor.LaxMonoidal.μ F R X ≫ F.map γ[R, X] := rfl

example (F : C ⥤ D) [F.LaxMonoidal] {R X Y : C} [MonObj R] [ModObj R X] [ModObj R Y]
    (f : X ⟶ Y) [IsModHom R f] :
    (Functor.mapModObj F R X).smul ≫ F.map f =
      (F.obj R ◁ F.map f) ≫ (Functor.mapModObj F R Y).smul := by
  let := Functor.mapModObj F R X
  let := Functor.mapModObj F R Y
  exact (Functor.mapModObj_hom F f).smul_hom

/-- Pulling the image action back along a fully faithful monoidal functor recovers the original
action, since `δ ≫ μ = 𝟙`. -/
example {F : C ⥤ D} [F.Monoidal] (hF : F.FullyFaithful) (R X : C) [MonObj R] [ModObj R X] :
    letI := Functor.mapModObj F R X
    (hF.pullbackModObj R X).smul = γ[R, X] := by
  let := Functor.mapModObj F R X
  apply hF.map_injective
  change F.map (hF.preimage (Functor.OplaxMonoidal.δ F R X ≫
    Functor.LaxMonoidal.μ F R X ≫ F.map γ[R, X])) = F.map γ[R, X]
  rw [hF.map_preimage, Functor.Monoidal.δ_μ_assoc]

end ModFunctorTest
