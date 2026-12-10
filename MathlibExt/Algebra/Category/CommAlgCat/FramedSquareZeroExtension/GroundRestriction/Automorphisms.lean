/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Derivations
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Ground restriction of actual framed automorphism groups

The faithful ground-restriction functor acts through Mathlib's native mapAut
homomorphism. Its native derivation is the original derivation restricted to
the smaller ground. The original automorphism group identifies with the
multiplicative form of the actual structural-precomposition kernel. A
restricted-ground automorphism lifts precisely when its actual derivation
annihilates the larger-ground image.
-/

@[expose] public noncomputable section

universe uR uk u

open CategoryTheory
open scoped ModuleCat.Algebra CommAlgCat.FramedGroundScalars

namespace CommAlgCat.FramedSquareZeroExtension.Aut

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k] [Algebra R k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
local notation "groundMap" => algebraMap R k

/-- The actual categorical automorphism map of the native restriction functor. -/
def restrictGroundMap (e : FramedSquareZeroExtension S M) :
    CategoryTheory.Aut e →* CategoryTheory.Aut (e.restrictGround groundMap) :=
  (restrictGroundFunctor groundMap S M).mapAut

/-- The actual restricted automorphism keeps its original restricted framed hom. -/
@[simp]
theorem restrictGroundMap_hom (e : FramedSquareZeroExtension S M) (a : CategoryTheory.Aut e) :
    (restrictGroundMap (R := R) e a).asIso.hom = a.asIso.hom.restrictGround groundMap := rfl

/-- The native automorphism of a derivation commutes with the actual ground restriction. -/
@[simp]
theorem restrictGroundMap_ofDerivation (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    restrictGroundMap (R := R) e (ofDerivation e d) =
      ofDerivation (e.restrictGround groundMap) (restrictGroundDerivation (R := R) d) := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.restrictGround_ofDerivation (R := R) e d

/-- The actual native derivation is restricted along the original ground map. -/
@[simp]
theorem restrictGroundMap_toDerivation (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut e) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (restrictGroundMap (R := R) e a) =
      restrictGroundDerivation (R := R) (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) :=
  Hom.restrictGround_toDerivation (R := R) a.asIso.hom

/-- Faithfulness keeps the actual original native automorphism group injective. -/
theorem restrictGroundMap_injective (e : FramedSquareZeroExtension S M) :
    Function.Injective (restrictGroundMap (R := R) e) := by
  intro a b hab
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  apply Hom.restrictGround_injective groundMap
  exact congrArg (fun x : CategoryTheory.Aut (e.restrictGround groundMap) => x.asIso.hom) hab

/-- Actual original automorphisms identify with the native larger-ground kernel. -/
def groundKernelMulEquiv (e : FramedSquareZeroExtension S M) :
    CategoryTheory.Aut e ≃* Multiplicative (groundDerivationKernel (R := R) (S := S) (M := M)) :=
  (derivationMulEquiv e).trans
    (AddEquiv.toMultiplicative ((restrictGroundDerivationEquiv (R := R) (S := S) (M := M)).toAddEquiv))

/-- The actual kernel coordinate is the derivation of the actual restricted automorphism. -/
@[simp]
theorem groundKernelMulEquiv_apply (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut e) :
    (Multiplicative.toAdd (groundKernelMulEquiv (R := R) e a)).val =
      CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (restrictGroundMap (R := R) e a) :=
  (restrictGroundMap_toDerivation (R := R) e a).symm

/-- The exact lift condition is native vanishing on the original larger-ground image. -/
theorem exists_restrictGroundMap_eq_iff (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut (e.restrictGround groundMap)) :
    (∃ b : CategoryTheory.Aut e, restrictGroundMap (R := R) e b = a) ↔
      ∀ c : k, CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a (algebraMap k ↥S c) = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    intro c
    rw [restrictGroundMap_toDerivation]
    exact (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation b).map_algebraMap c
  · intro ha
    let d := ascendGroundDerivation (R := R)
      (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) ha
    refine ⟨ofDerivation e d, ?_⟩
    rw [restrictGroundMap_ofDerivation, restrictGroundDerivation_ascendGroundDerivation]
    exact ofDerivation_toDerivation a

end CommAlgCat.FramedSquareZeroExtension.Aut
