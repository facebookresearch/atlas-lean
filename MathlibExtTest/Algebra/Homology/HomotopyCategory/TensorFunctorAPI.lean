/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Algebra.Homology.HomotopyCategory.TensorFunctor

/-!
# Public native tensor and homotopy-category API

The ring and the two module carrier universes are independent. These examples
use the native total tensor, its original pure values, and native homotopy
classes through one focused import.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CochainComplex.ModuleTensor

assert_not_exists CochainComplex.ModuleTensor.homTensorComparison

universe u v w

variable (R : Type u) [CommRing R]

attribute [local instance] tensorHasMapBifunctorAt

-- Clients can install the named provider and infer the native totalization.
example (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{w} R) ℤ) :
    HomologicalComplex.HasMapBifunctor P Q (ModuleCat.tensorBifunctorAt R) (.up ℤ) := by
  infer_instance

-- The codomain universe is the maximum of the independent carrier universes.
example : HomotopyCategory (ModuleCat.{v} R) (.up ℤ) ⥤
    HomotopyCategory (ModuleCat.{w} R) (.up ℤ) ⥤
      HomotopyCategory (ModuleCat.{max v w} R) (.up ℤ) :=
  tensorHomotopyBifunctor R

example (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (Q : CochainComplex (ModuleCat.{w} R) ℤ) :
    mapAt R (𝟙 P) (𝟙 Q) = 𝟙 (complexAt R P Q) :=
  CategoryTheory.congr_app ((bifunctorAt R).map_id P) Q

example {P P' P'' : CochainComplex (ModuleCat.{v} R) ℤ}
    (f : P ⟶ P') (f' : P' ⟶ P'') (Q : CochainComplex (ModuleCat.{w} R) ℤ) :
    mapAt R (f ≫ f') (𝟙 Q) = mapAt R f (𝟙 Q) ≫ mapAt R f' (𝟙 Q) :=
  CategoryTheory.congr_app ((bifunctorAt R).map_comp f f') Q

example (P : CochainComplex (ModuleCat.{v} R) ℤ)
    {Q Q' Q'' : CochainComplex (ModuleCat.{w} R) ℤ}
    (g : Q ⟶ Q') (g' : Q' ⟶ Q'') :
    mapAt R (𝟙 P) (g ≫ g') = mapAt R (𝟙 P) g ≫ mapAt R (𝟙 P) g' :=
  ((bifunctorAt R).obj P).map_comp g g'

-- The total degree zero summand retains both original factor values.
example {P P' : CochainComplex (ModuleCat.{v} R) ℤ}
    {Q Q' : CochainComplex (ModuleCat.{w} R) ℤ}
    (f : P ⟶ P') (g : Q ⟶ Q') (x : P.X (-1)) (y : Q.X 1) :
    ((mapAt R f g).f 0).hom (mkAt R P Q (-1) 1 0 (by decide) x y) =
      mkAt R P' Q' (-1) 1 0 (by decide) ((f.f (-1)).hom x) ((g.f 1).hom y) := by
  rw [mapAt_mk]

-- Public simp exposes the original second-variable quotient map.
example (P : CochainComplex (ModuleCat.{v} R) ℤ)
    {Q Q' : CochainComplex (ModuleCat.{w} R) ℤ} (g : Q ⟶ Q') :
    ((tensorHomotopyBifunctor R).obj
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).obj P)).map
        ((HomotopyCategory.quotient (ModuleCat.{w} R) (.up ℤ)).map g) =
      (HomotopyCategory.quotient (ModuleCat.{max v w} R) (.up ℤ)).map
        (mapAt R (𝟙 P) g) := by
  simp [HomotopyCategory.quotient_obj_as]

-- Public simp also exposes the original first-variable quotient map.
example {P P' : CochainComplex (ModuleCat.{v} R) ℤ} (f : P ⟶ P')
    (Q : HomotopyCategory (ModuleCat.{w} R) (.up ℤ)) :
    ((tensorHomotopyBifunctor R).map
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (.up ℤ)).map f)).app Q =
      (HomotopyCategory.quotient (ModuleCat.{max v w} R) (.up ℤ)).map
        (mapAt R f (𝟙 Q.as)) := by
  simp

-- Actual homotopies in both variables identify the simultaneous quotient maps.
example {P P' : CochainComplex (ModuleCat.{v} R) ℤ}
    {f f' : P ⟶ P'} (hf : Homotopy f f')
    {Q Q' : CochainComplex (ModuleCat.{w} R) ℤ}
    {g g' : Q ⟶ Q'} (hg : Homotopy g g') :
    (HomotopyCategory.quotient (ModuleCat.{max v w} R) (.up ℤ)).map (mapAt R f g) =
      (HomotopyCategory.quotient (ModuleCat.{max v w} R) (.up ℤ)).map (mapAt R f' g') :=
  HomotopyCategory.eq_of_homotopy _ _ (mapAtHomotopy R hf hg)
