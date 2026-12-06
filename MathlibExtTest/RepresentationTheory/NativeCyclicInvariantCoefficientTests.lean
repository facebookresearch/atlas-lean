/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.EnoughInjectives
import MathlibExt.RepresentationTheory.InvariantsHom
import MathlibExt.RepresentationTheory.GroupCohomology.RightDerivedInvariants
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Data.ZMod.Basic

/-!
# Nonzero degree-one cyclic classes under a noninvertible coefficient map

The coefficients are the actual trivial F2² representation. Its projection
onto the first coordinate is nonzero, kills the second coordinate, and is
not invertible. The identity character is formed before any derived
comparison. Native H1 and actual ordinary-derived coefficient maps send
its reader value (1,1) to (1,0). The C4-to-C2 subgroup restriction kills the
C4 class, while the independently formed C2 class remains nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace NativeCyclicInvariantCoefficientTests

private abbrev k := ZMod 2
private abbrev C4 := Multiplicative (ZMod 4)
private abbrev C2 := Multiplicative (ZMod 2)
private abbrev V := k × k
private abbrev M4 : Rep k C4 := Rep.trivial k C4 V
private abbrev M2 : Rep k C2 := Rep.trivial k C2 V
private instance ext4 : HasExt.{0} (Rep.{0} k C4) := hasExt_of_enoughInjectives _
private instance ext2 : HasExt.{0} (Rep.{0} k C2) := hasExt_of_enoughInjectives _

private def projectionLinear : V →ₗ[k] V where
  toFun x := (x.1, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
private def p4 : M4 ⟶ M4 := Rep.ofHom ⟨projectionLinear, fun _ => rfl⟩
private def p2 : M2 ⟶ M2 := Rep.ofHom ⟨projectionLinear, fun _ => rfl⟩

private def quotientMap : C4 →* C2 where
  toFun g := Multiplicative.ofAdd ((ZMod.castHom (by decide : 2 ∣ 4) k) g.toAdd)
  map_one' := by change (ZMod.castHom (by decide : 2 ∣ 4) k) 0 = 0; exact map_zero _
  map_mul' g h := by
    change (ZMod.castHom (by decide : 2 ∣ 4) k) (g.toAdd + h.toAdd) = _
    exact map_add _ _ _
private def subgroupMap : C2 →* C4 where
  toFun g := Multiplicative.ofAdd (2 * (g.toAdd.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

private def character4 (v : V) : Additive C4 →+ V where
  toFun g := (quotientMap g.toMul).toAdd • v
  map_zero' := by change (0 : k) • v = 0; exact zero_smul _ _
  map_add' g h := by
    change (quotientMap (g.toMul * h.toMul)).toAdd • v = _
    rw [quotientMap.map_mul]
    exact add_smul _ _ _
private def character2 (v : V) : Additive C2 →+ V where
  toFun g := g.toMul.toAdd • v
  map_zero' := zero_smul _ _
  map_add' g h := add_smul _ _ _
private def cocycle4 (v : V) : cocycles₁ M4 := (cocycles₁IsoOfIsTrivial M4).inv (character4 v)
private def cocycle2 (v : V) : cocycles₁ M2 := (cocycles₁IsoOfIsTrivial M2).inv (character2 v)
private def class4 (v : V) : H1 M4 := H1π M4 (cocycle4 v)
private def class2 (v : V) : H1 M2 := H1π M2 (cocycle2 v)
private def reader4 (x : H1 M4) : V :=
  (H1IsoOfIsTrivial M4).hom x (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 4)))
private def reader2 (x : H1 M2) : V :=
  (H1IsoOfIsTrivial M2).hom x (Additive.ofMul (Multiplicative.ofAdd (1 : k)))
private lemma reader4_class (v : V) : reader4 (class4 v) = v := by
  rw [reader4, class4, H1IsoOfIsTrivial_H1π_apply_apply]
  change (1 : k) • v = v
  exact one_smul _ _
private lemma reader2_class (v : V) : reader2 (class2 v) = v := by
  rw [reader2, class2, H1IsoOfIsTrivial_H1π_apply_apply]
  exact one_smul _ _
private lemma class4_nonzero : class4 (1, 1) ≠ 0 := by
  intro h
  have hv := congrArg reader4 h
  rw [reader4_class] at hv
  have hz : reader4 0 = 0 := by simp only [reader4, map_zero]; rfl
  rw [hz] at hv
  exact (by decide : (1, 1 : V) ≠ 0) hv
private lemma class2_nonzero : class2 (1, 1) ≠ 0 := by
  intro h
  have hv := congrArg reader2 h
  rw [reader2_class] at hv
  have hz : reader2 0 = 0 := by simp only [reader2, map_zero]; rfl
  rw [hz] at hv
  exact (by decide : (1, 1 : V) ≠ 0) hv

private lemma coefficient4_reader :
    reader4 (map (MonoidHom.id C4) p4 1 (class4 (1, 1))) = (1, 0) := by
  have h := congrArg (fun f : ModuleCat.of k (cocycles₁ M4) ⟶ H1 M4 => f (cocycle4 (1, 1)))
    (H1π_comp_map (MonoidHom.id C4) p4)
  change map (MonoidHom.id C4) p4 1 (class4 (1, 1)) =
    H1π M4 (mapCocycles₁ (MonoidHom.id C4) p4 (cocycle4 (1, 1))) at h
  rw [h, reader4, H1IsoOfIsTrivial_H1π_apply_apply]
  change projectionLinear ((1 : k) • (1, 1 : V)) = (1, 0)
  rfl
private lemma coefficient2_reader :
    reader2 (map (MonoidHom.id C2) p2 1 (class2 (1, 1))) = (1, 0) := by
  have h := congrArg (fun f : ModuleCat.of k (cocycles₁ M2) ⟶ H1 M2 => f (cocycle2 (1, 1)))
    (H1π_comp_map (MonoidHom.id C2) p2)
  change map (MonoidHom.id C2) p2 1 (class2 (1, 1)) =
    H1π M2 (mapCocycles₁ (MonoidHom.id C2) p2 (cocycle2 (1, 1))) at h
  rw [h, reader2, H1IsoOfIsTrivial_H1π_apply_apply]
  change projectionLinear ((1 : k) • (1, 1 : V)) = (1, 0)
  rfl

private def I4 : InjectiveResolution M4 := InjectiveResolution.of M4
private def I2 : InjectiveResolution M2 := InjectiveResolution.of M2
private def compare4 := rightDerivedInvariantsAddEquiv M4 I4 1
private def compare2 := rightDerivedInvariantsAddEquiv M2 I2 1
private def derived4 : ((Rep.invariantsFunctor k C4).rightDerived 1).obj M4 :=
  compare4.symm (class4 (1, 1))
private def derived2 : ((Rep.invariantsFunctor k C2).rightDerived 1).obj M2 :=
  compare2.symm (class2 (1, 1))
private def lift4 : InjectiveResolution.Hom I4 I4 p4 := InjectiveResolution.descHom p4 I4 I4
private def lift2 : InjectiveResolution.Hom I2 I2 p2 := InjectiveResolution.descHom p2 I2 I2
private lemma derived4_reader :
    reader4 (compare4 (((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derived4)) = (1, 0) := by
  have h := rightDerivedInvariantsAddEquiv_naturality I4 I4 lift4 1 derived4
  change compare4 (((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derived4) =
    map (MonoidHom.id C4) p4 1 (compare4 derived4) at h
  rw [h]
  have hc : compare4 derived4 = class4 (1, 1) := compare4.apply_symm_apply _
  rw [hc]
  exact coefficient4_reader
private lemma derived2_reader :
    reader2 (compare2 (((Rep.invariantsFunctor k C2).rightDerived 1).map p2 derived2)) = (1, 0) := by
  have h := rightDerivedInvariantsAddEquiv_naturality I2 I2 lift2 1 derived2
  change compare2 (((Rep.invariantsFunctor k C2).rightDerived 1).map p2 derived2) =
    map (MonoidHom.id C2) p2 1 (compare2 derived2) at h
  rw [h]
  have hc : compare2 derived2 = class2 (1, 1) := compare2.apply_symm_apply _
  rw [hc]
  exact coefficient2_reader

private lemma projection_not_mono : ¬ Mono p4 := by
  intro h
  let : Mono p4 := h
  have hi := (Rep.mono_iff_injective p4).1 inferInstance
  have hv : p4.hom (0, 1) = p4.hom (0, 0) := rfl
  exact (by decide : (0, 1 : V) ≠ (0, 0)) (hi hv)
private lemma projection_not_iso : ¬ IsIso p4 := by
  intro h
  let : IsIso p4 := h
  exact projection_not_mono inferInstance

private lemma restriction_class_zero :
    map subgroupMap (𝟙 (Rep.res subgroupMap M4)) 1 (class4 (1, 1)) = 0 := by
  have hz : mapCocycles₁ subgroupMap (𝟙 (Rep.res subgroupMap M4)) (cocycle4 (1, 1)) = 0 := by
    apply Subtype.ext
    funext g
    change (quotientMap (subgroupMap g)).toAdd • (1, 1 : V) = 0
    have h : ∀ g : C2, quotientMap (subgroupMap g) = 1 := by decide
    rw [h g]
    exact zero_smul _ _
  have h := congrArg (fun f : ModuleCat.of k (cocycles₁ M4) ⟶ H1 (Rep.res subgroupMap M4) =>
    f (cocycle4 (1, 1))) (H1π_comp_map subgroupMap (𝟙 (Rep.res subgroupMap M4)))
  change map subgroupMap (𝟙 (Rep.res subgroupMap M4)) 1 (class4 (1, 1)) =
    H1π (Rep.res subgroupMap M4) (mapCocycles₁ subgroupMap (𝟙 _) (cocycle4 (1, 1))) at h
  rw [h, hz, (H1π (Rep.res subgroupMap M4)).hom.map_zero]

private theorem second_class_nonzero : class4 (0, 1) ≠ 0 := by
  intro hz
  have h := congrArg reader4 hz
  rw [reader4_class] at h
  have h0 : reader4 0 = 0 := by simp only [reader4, map_zero]; rfl
  rw [h0] at h
  exact (by decide : (0, 1 : V) ≠ 0) h
private theorem second_class_killed : map (MonoidHom.id C4) p4 1 (class4 (0, 1)) = 0 := by
  have hz : mapCocycles₁ (MonoidHom.id C4) p4 (cocycle4 (0, 1)) = 0 := by
    apply Subtype.ext
    funext g
    change projectionLinear ((quotientMap g).toAdd • (0, 1 : V)) = 0
    change ((quotientMap g).toAdd * (0 : k), (0 : k)) = (0, 0)
    rw [mul_zero]
  have h := congrArg (fun f : ModuleCat.of k (cocycles₁ M4) ⟶ H1 M4 => f (cocycle4 (0, 1)))
    (H1π_comp_map (MonoidHom.id C4) p4)
  change map (MonoidHom.id C4) p4 1 (class4 (0, 1)) = H1π M4
    (mapCocycles₁ (MonoidHom.id C4) p4 (cocycle4 (0, 1))) at h
  rw [h, hz, (H1π M4).hom.map_zero]
private def derivedKernel : ((Rep.invariantsFunctor k C4).rightDerived 1).obj M4 :=
  compare4.symm (class4 (0, 1))
private theorem derivedKernel_nonzero : derivedKernel ≠ 0 := by
  intro h
  have hc := congrArg compare4 h
  have hi : compare4 derivedKernel = class4 (0, 1) := compare4.apply_symm_apply _
  rw [hi, compare4.map_zero] at hc
  exact second_class_nonzero hc
private theorem derivedKernel_killed :
    ((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derivedKernel = 0 := by
  apply compare4.injective
  have h := rightDerivedInvariantsAddEquiv_naturality I4 I4 lift4 1 derivedKernel
  change compare4 (((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derivedKernel) =
    map (MonoidHom.id C4) p4 1 (compare4 derivedKernel) at h
  have hi : compare4 derivedKernel = class4 (0, 1) := compare4.apply_symm_apply _
  rw [h, hi, second_class_killed, compare4.map_zero]
private theorem derived_projection_not_mono :
    ¬ Mono (((Rep.invariantsFunctor k C4).rightDerived 1).map p4) := by
  intro h
  let : Mono (((Rep.invariantsFunctor k C4).rightDerived 1).map p4) := h
  have hi := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hz : ((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derivedKernel =
      ((Rep.invariantsFunctor k C4).rightDerived 1).map p4 0 :=
    derivedKernel_killed.trans (((Rep.invariantsFunctor k C4).rightDerived 1).map p4).hom.map_zero.symm
  exact derivedKernel_nonzero (hi hz)

example : class4 (1, 1) ≠ 0 ∧ class2 (1, 1) ≠ 0 := ⟨class4_nonzero, class2_nonzero⟩
example : reader4 (map (MonoidHom.id C4) p4 1 (class4 (1, 1))) = (1, 0) := coefficient4_reader
example : reader2 (map (MonoidHom.id C2) p2 1 (class2 (1, 1))) = (1, 0) := coefficient2_reader
example : reader4 (compare4 (((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derived4)) =
    (1, 0) := derived4_reader
example : reader2 (compare2 (((Rep.invariantsFunctor k C2).rightDerived 1).map p2 derived2)) =
    (1, 0) := derived2_reader
example : reader4 (map (MonoidHom.id C4) p4 1 (class4 (1, 1))) ≠ (1, 1) ∧
    reader4 (map (MonoidHom.id C4) p4 1 (class4 (1, 1))) ≠ 0 := by
  rw [coefficient4_reader]
  exact ⟨by decide, by decide⟩
example : ¬ IsIso p4 := projection_not_iso
example : map subgroupMap (𝟙 (Rep.res subgroupMap M4)) 1 (class4 (1, 1)) = 0 := restriction_class_zero

example : derivedKernel ≠ 0 ∧ ((Rep.invariantsFunctor k C4).rightDerived 1).map p4 derivedKernel = 0 :=
  ⟨derivedKernel_nonzero, derivedKernel_killed⟩
example : ¬ Mono (((Rep.invariantsFunctor k C4).rightDerived 1).map p4) := derived_projection_not_mono

end NativeCyclicInvariantCoefficientTests
