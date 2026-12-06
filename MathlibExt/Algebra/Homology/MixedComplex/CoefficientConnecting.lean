/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingBaseChange
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Flat scalar extension of nonsplit mixed connecting maps

Flatness belongs to the regular target ring, restricted along the given ring
map. The three input coefficient modules may have torsion and need not be
flat. The comparison on homology is obtained from this exactness, and the
connecting and Bδ formulas use the actual extended coefficient maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.ChangeOfRings

universe uR uT w

namespace MixedComplex.NonsplitConnecting

variable {R : Type uR} {T : Type uT} [CommRing R] [CommRing T] (f : R →+* T)

/-- Native scalar extension is additive at the chosen module carrier height. -/
instance nonsplitExtendScalars_additive : (ModuleCat.extendScalars.{uR, uT, w} f).Additive where
  map_add {M N g h} := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (ModuleCat.extendScalars f).map (g + h) ((1 : T) ⊗ₜ[R,f] m) =
      (ModuleCat.extendScalars f).map g ((1 : T) ⊗ₜ[R,f] m) +
        (ModuleCat.extendScalars f).map h ((1 : T) ⊗ₜ[R,f] m)
    rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
      ModuleCat.ExtendScalars.map_tmul]
    change (1 : T) ⊗ₜ[R,f] (g.hom m + h.hom m) =
      (1 : T) ⊗ₜ[R,f] g.hom m + (1 : T) ⊗ₜ[R,f] h.hom m
    exact TensorProduct.tmul_add _ _ _

/-- Exactness is preserved by the flat restricted regular target module. -/
theorem nonsplitExtendScalars_exact
    [Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T))]
    (A : ShortComplex (ModuleCat.{w} R)) (hA : A.Exact) :
    (A.map (ModuleCat.extendScalars f)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hA ⊢
  have h := Module.Flat.lTensor_exact
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)) hA
  change Function.Exact
    (A.f.hom.lTensor ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)))
    (A.g.hom.lTensor ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)))
  exact h

instance nonsplitExtendScalars_finiteLimits
    [Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T))] :
    PreservesFiniteLimits (ModuleCat.extendScalars.{uR, uT, w} f) :=
  (((Functor.exact_tfae (ModuleCat.extendScalars.{uR, uT, w} f)).out 2 4).mp
    (nonsplitExtendScalars_exact f)).1

instance nonsplitExtendScalars_finiteColimits
    [Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T))] :
    PreservesFiniteColimits (ModuleCat.extendScalars.{uR, uT, w} f) :=
  (((Functor.exact_tfae (ModuleCat.extendScalars.{uR, uT, w} f)).out 2 4).mp
    (nonsplitExtendScalars_exact f)).2

variable [Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T))]

/-- Scalar extension of an actual mixed short complex. -/
abbrev scalarSequence (A : ShortComplex (MixedComplex (ModuleCat.{w} R))) :=
  A.map (imageFunctor (ModuleCat.extendScalars f))

/-- Actual underlying short exactness survives flat scalar extension. -/
theorem scalarSequence_shortExact (A : ShortComplex (MixedComplex (ModuleCat.{w} R)))
    (hA : (A.map (MixedComplex.underlyingFunctor (ModuleCat R))).ShortExact) :
    ((scalarSequence f A).map (MixedComplex.underlyingFunctor _)).ShortExact :=
  imageShortExact (ModuleCat.extendScalars f) A hA

/-- The flat scalar comparison on homology, without a result-isomorphism premise. -/
abbrev scalarHomologyComparison (M : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :=
  homologyComparison (ModuleCat.extendScalars f) M n

/-- The native connecting morphism commutes with flat scalar extension. -/
theorem scalar_connecting (A : ShortComplex (MixedComplex (ModuleCat.{w} R)))
    (hA : (A.map (MixedComplex.underlyingFunctor (ModuleCat R))).ShortExact) (n : ℕ) :
    (scalarHomologyComparison f A.X₃ (n + 1)).inv ≫
        connecting (scalarSequence f A) (scalarSequence_shortExact f A hA) n ≫
        (scalarHomologyComparison f A.X₁ n).hom =
      (ModuleCat.extendScalars f).map (connecting A hA n) :=
  connecting_image_conjugate (ModuleCat.extendScalars f) A hA n

/-- The B operator under actual flat scalar extension. -/
theorem scalar_homologyB (M : MixedComplex (ModuleCat.{w} R)) (n : ℕ) :
    (scalarHomologyComparison f M n).inv ≫
        (imageObj (ModuleCat.extendScalars f) M).homologyB n ≫
        (scalarHomologyComparison f M (n + 1)).hom =
      (ModuleCat.extendScalars f).map (M.homologyB n) :=
  homologyB_image_conjugate (ModuleCat.extendScalars f) M n

/-- The scalar Bδ square keeps the minus sign of the original mixed sequence. -/
theorem scalar_connecting_B (A : ShortComplex (MixedComplex (ModuleCat.{w} R)))
    (hA : (A.map (MixedComplex.underlyingFunctor (ModuleCat R))).ShortExact) (n : ℕ) :
    (scalarHomologyComparison f A.X₃ (n + 1)).inv ≫
        connecting (scalarSequence f A) (scalarSequence_shortExact f A hA) n ≫
        (imageObj (ModuleCat.extendScalars f) A.X₁).homologyB n ≫
        (scalarHomologyComparison f A.X₁ (n + 1)).hom =
      -((ModuleCat.extendScalars f).map
        (A.X₃.homologyB (n + 1) ≫ connecting A hA (n + 1))) :=
  connecting_B_image (ModuleCat.extendScalars f) A hA n

/-- A scalar coefficient arrow acts on each actual elementary tensor. -/
theorem scalar_map_tmul {M N : ModuleCat.{w} R} (g : M ⟶ N) (t : T) (m : M) :
    ((ModuleCat.extendScalars f).map g).hom (t ⊗ₜ[R,f] m) = t ⊗ₜ[R,f] g.hom m :=
  ModuleCat.ExtendScalars.map_tmul f g t m

/-- Scalar extension of a raw cycle represents the image of its original class. -/
theorem scalar_cycleClass (M : MixedComplex (ModuleCat.{w} R)) (n : ℕ) {P : ModuleCat.{w} R}
    (a : P ⟶ M.underlying.X n)
    (ha : a ≫ M.underlying.d n ((ComplexShape.down ℕ).next n) = 0) :
    let F := ModuleCat.extendScalars f
    let K := (F.mapHomologicalComplex (.down ℕ)).obj M.underlying
    let haF : F.map a ≫ K.d n ((ComplexShape.down ℕ).next n) = 0 := by
      rw [← F.map_comp, ha, F.map_zero]
    cycleClass K n (F.map a) haF ≫ (scalarHomologyComparison f M n).hom =
      F.map (cycleClass M.underlying n a ha) :=
  HomologicalComplex.mapCycleClass_homologyIso (ModuleCat.extendScalars f) M.underlying n
    ((ComplexShape.down ℕ).next n) rfl a ha

end MixedComplex.NonsplitConnecting
