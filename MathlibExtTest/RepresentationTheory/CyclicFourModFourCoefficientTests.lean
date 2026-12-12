/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.EnoughInjectives
import MathlibExt.RepresentationTheory.GroupCohomology.RightDerivedInvariants
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Data.ZMod.Basic

/-!
# Negative coefficient maps and nonzero cyclic restriction over ZMod 4

The order-four character has reader value (1,1). Positive and negative
projections give (1,0) and (3,0), respectively. Restriction to the order-two
subgroup has value (2,2), which is nonzero. This is a concrete control for the
characteristic-two vanishing used elsewhere; no universal restriction-zero
or sign-insensitivity statement is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CyclicFourModFourCoefficientTests

private abbrev R := ZMod 4
private abbrev G := Multiplicative R
private abbrev H := Multiplicative (ZMod 2)
private abbrev V := R × R
private abbrev M : Rep R G := Rep.trivial R G V
private instance smallExt : HasExt.{0} (Rep.{0} R G) := hasExt_of_enoughInjectives _
private def pLinear : V →ₗ[R] V where
  toFun x := (x.1, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
private def p : M ⟶ M := Rep.ofHom ⟨pLinear, fun _ => rfl⟩
private def character (v : V) : Additive G →+ V where
  toFun g := g.toMul.toAdd • v
  map_zero' := zero_smul _ _
  map_add' g h := add_smul _ _ _
private def cocycle (v : V) : cocycles₁ M := (cocycles₁IsoOfIsTrivial M).inv (character v)
private def nativeClass (v : V) : H1 M := H1π M (cocycle v)
private def reader (x : H1 M) : V :=
  (H1IsoOfIsTrivial M).hom x (Additive.ofMul (Multiplicative.ofAdd (1 : R)))
private lemma reader_class (v : V) : reader (nativeClass v) = v := by
  rw [reader, nativeClass, H1IsoOfIsTrivial_H1π_apply_apply]
  exact one_smul _ _
private lemma class_nonzero : nativeClass (1, 1) ≠ 0 := by
  intro h
  have hx := congrArg reader h
  rw [reader_class] at hx
  have hz : reader 0 = 0 := by simp only [reader, map_zero]; rfl
  rw [hz] at hx
  exact (by decide : (1, 1 : V) ≠ 0) hx

private lemma coefficient_reader (f : M ⟶ M) (v : V) :
    reader (map (MonoidHom.id G) f 1 (nativeClass v)) = f.hom v := by
  have h := congrArg (fun f : ModuleCat.of R (cocycles₁ M) ⟶ H1 M => f (cocycle v))
    (H1π_comp_map (MonoidHom.id G) f)
  change map (MonoidHom.id G) f 1 (nativeClass v) =
    H1π M (mapCocycles₁ (MonoidHom.id G) f (cocycle v)) at h
  rw [h, reader, H1IsoOfIsTrivial_H1π_apply_apply]
  change f.hom ((1 : R) • v) = f.hom v
  rw [one_smul]

private def subgroupMap : H →* G where
  toFun g := Multiplicative.ofAdd (2 * (g.toAdd.val : R))
  map_one' := by decide
  map_mul' := by decide
private def restrictedReader (x : H1 (Rep.res subgroupMap M)) : V :=
  (H1IsoOfIsTrivial (Rep.res subgroupMap M)).hom x
    (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))
private lemma restriction_value :
    restrictedReader (map subgroupMap (𝟙 (Rep.res subgroupMap M)) 1 (nativeClass (1, 1))) = (2, 2) := by
  have h := congrArg (fun f : ModuleCat.of R (cocycles₁ M) ⟶ H1 (Rep.res subgroupMap M) =>
    f (cocycle (1, 1))) (H1π_comp_map subgroupMap (𝟙 (Rep.res subgroupMap M)))
  change map subgroupMap (𝟙 _) 1 (nativeClass (1, 1)) =
    H1π (Rep.res subgroupMap M) (mapCocycles₁ subgroupMap (𝟙 _) (cocycle (1, 1))) at h
  rw [h, restrictedReader, H1IsoOfIsTrivial_H1π_apply_apply]
  change (2 : R) • (1, 1 : V) = (2, 2)
  decide

private def I : InjectiveResolution M := InjectiveResolution.of M
private def compare := rightDerivedInvariantsAddEquiv M I 1
private def rawDerived : ((Rep.invariantsFunctor R G).rightDerived 1).obj M :=
  compare.symm (nativeClass (1, 1))
private def negativeLift : InjectiveResolution.Hom I I (-p) := InjectiveResolution.descHom (-p) I I
private lemma derived_negative_value :
    reader (compare (((Rep.invariantsFunctor R G).rightDerived 1).map (-p) rawDerived)) = (3, 0) := by
  have h := rightDerivedInvariantsAddEquiv_naturality I I negativeLift 1 rawDerived
  change compare (((Rep.invariantsFunctor R G).rightDerived 1).map (-p) rawDerived) =
    map (MonoidHom.id G) (-p) 1 (compare rawDerived) at h
  rw [h]
  have hc : compare rawDerived = nativeClass (1, 1) := compare.apply_symm_apply _
  rw [hc, coefficient_reader]
  change -(pLinear (1, 1)) = (3, 0)
  decide

example : nativeClass (1, 1) ≠ 0 := class_nonzero
example : reader (map (MonoidHom.id G) p 1 (nativeClass (1, 1))) = (1, 0) := by
  rw [coefficient_reader]; rfl
example : reader (map (MonoidHom.id G) (-p) 1 (nativeClass (1, 1))) = (3, 0) := by
  rw [coefficient_reader]; decide
example : reader (map (MonoidHom.id G) (-p) 1 (nativeClass (1, 1))) ≠
    reader (map (MonoidHom.id G) p 1 (nativeClass (1, 1))) := by
  rw [coefficient_reader, coefficient_reader]
  decide
example : restrictedReader (map subgroupMap (𝟙 (Rep.res subgroupMap M)) 1 (nativeClass (1, 1))) =
    (2, 2) := restriction_value
example : map subgroupMap (𝟙 (Rep.res subgroupMap M)) 1 (nativeClass (1, 1)) ≠ 0 := by
  intro h
  have hv := congrArg restrictedReader h
  rw [restriction_value] at hv
  have hz : restrictedReader 0 = 0 := by simp only [restrictedReader, map_zero]; rfl
  rw [hz] at hv
  exact (by decide : (2, 2 : V) ≠ 0) hv
example : reader (compare (((Rep.invariantsFunctor R G).rightDerived 1).map (-p) rawDerived)) =
    (3, 0) := derived_negative_value

end CyclicFourModFourCoefficientTests
