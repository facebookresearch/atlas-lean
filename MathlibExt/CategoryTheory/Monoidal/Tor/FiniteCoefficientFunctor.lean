/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteLength
public import MathlibExt.CategoryTheory.Linear.FullSubcategory
public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerSplit
public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerIso
public import MathlibExt.CategoryTheory.Monoidal.TorLinearity
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Finite-length-valued coefficient Tor functors

For a fixed second coefficient N, the source is the native full subcategory of modules M
admitting actual FiniteTorData for (M,N). Each degree of native Tor followed by evaluation
corestricts to finite-length modules, with native additive and scalar-linear inference.

A map N to N' gives a natural transformation on the common source of coefficients finite
for both pairs. Its construction is linear in that map. Source membership is an explicit
finite-data condition, earned through the existing resolution, retract or split constructors;
it is not an unconditional finite-Tor theorem. The original common commutative-ring/module
universe is retained, without a flatness or projectivity assumption on either coefficient.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

variable (R : Type u) [CommRing R]

/-- Coefficients with valid finite Tor data against a fixed module. Existence of those data
is the source-category membership condition, in the original common carrier universe. -/
def finiteTorCoefficientProperty (N : ModuleCat.{u} R) : ObjectProperty (ModuleCat.{u} R) :=
  fun M => Nonempty (FiniteTorData R M N)

/-- The native full subcategory of coefficients admitting finite Tor data against N. -/
abbrev FiniteTorCoefficient (N : ModuleCat.{u} R) :=
  (finiteTorCoefficientProperty R N).FullSubcategory

instance finiteTorCoefficientProperty_closedUnderIsomorphisms (N : ModuleCat.{u} R) :
    (finiteTorCoefficientProperty R N).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨h⟩ := h
    exact ⟨FiniteTorData.mapIso R h e (Iso.refl N)⟩

instance finiteTorCoefficientProperty_containsZero (N : ModuleCat.{u} R) :
    (finiteTorCoefficientProperty R N).ContainsZero where
  exists_zero := by
    refine ⟨(0 : ModuleCat.{u} R), isZero_zero _, ?_⟩
    refine ⟨{ cutoff := 0, length_ne_top := ?_, vanishes := ?_ }⟩
    · intro j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro j _hj
      exact (Tor (ModuleCat.{u} R) j ⋙
        (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N).map_isZero
          (isZero_zero (ModuleCat.{u} R))

namespace FiniteTorCoefficient

/-- Each degree of Tor, against arbitrary N, corestricts from coefficients with valid
finite data to finite-length modules. Native full-subcategory lifts provide additive and
R-linear inference; no chosen cutoff enters the maps. -/
abbrev torFunctor (N : ModuleCat.{u} R) (j : ℕ) :
    FiniteTorCoefficient R N ⥤ ModuleCat.FiniteLength.{u, u} R :=
  (ModuleCat.finiteLengthProperty.{u, u} R).lift
    ((finiteTorCoefficientProperty R N).ι ⋙ Tor (ModuleCat.{u} R) j ⋙
      (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N)
    (fun M => Module.length_ne_top_iff.mp
      (FiniteTorData.length_ne_top_all R (Classical.choice M.property) j))

/-- The common native source category for a map between two fixed second coefficients.
Each source module admits finite data for both pairs; the two cutoffs need not agree. -/
abbrev Pair (N N' : ModuleCat.{u} R) :=
  ((finiteTorCoefficientProperty R N) ⊓ finiteTorCoefficientProperty R N').FullSubcategory

/-- A map of second coefficients induces the native Tor natural transformation on their
common finite-data source. Both values are finite-length modules in the original common world. -/
def coefficientMap {N N' : ModuleCat.{u} R} (j : ℕ) (g : N ⟶ N') :
    (ObjectProperty.ιOfLE (inf_le_left :
      finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R N' ≤
        finiteTorCoefficientProperty R N) ⋙ torFunctor R N j) ⟶
    (ObjectProperty.ιOfLE (inf_le_right :
      finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R N' ≤
        finiteTorCoefficientProperty R N') ⋙ torFunctor R N' j) where
  app M := ObjectProperty.homMk (((Tor (ModuleCat.{u} R) j).obj M.obj).map g)
  naturality {M M'} f := by
    apply ObjectProperty.hom_ext
    change ((Tor (ModuleCat.{u} R) j).map f.hom).app N ≫
        ((Tor (ModuleCat.{u} R) j).obj M'.obj).map g =
      ((Tor (ModuleCat.{u} R) j).obj M.obj).map g ≫
        ((Tor (ModuleCat.{u} R) j).map f.hom).app N'
    exact (((Tor (ModuleCat.{u} R) j).map f.hom).naturality g).symm

/-- The second-coefficient natural transformation between finite-length-valued Tor
functors is R-linear in the coefficient map, with no scalar action or flatness premise added. -/
def coefficientMapLinear {N N' : ModuleCat.{u} R} (j : ℕ) :
    (N ⟶ N') →ₗ[R]
      ((ObjectProperty.ιOfLE (inf_le_left :
        finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R N' ≤
          finiteTorCoefficientProperty R N) ⋙ torFunctor R N j) ⟶
       (ObjectProperty.ιOfLE (inf_le_right :
        finiteTorCoefficientProperty R N ⊓ finiteTorCoefficientProperty R N' ≤
          finiteTorCoefficientProperty R N') ⋙ torFunctor R N' j)) where
  toFun := coefficientMap R j
  map_add' g h := by
    apply NatTrans.ext
    intro M
    apply ObjectProperty.hom_ext
    exact ((Tor (ModuleCat.{u} R) j).obj M.obj).map_add (f := g) (g := h)
  map_smul' r g := by
    apply NatTrans.ext
    intro M
    apply ObjectProperty.hom_ext
    exact ((Tor (ModuleCat.{u} R) j).obj M.obj).map_smul r g

end FiniteTorCoefficient
end CategoryTheory
