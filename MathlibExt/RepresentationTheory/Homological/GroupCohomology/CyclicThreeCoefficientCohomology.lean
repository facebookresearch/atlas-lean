/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicThreeCoefficientMaps
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ThreeNormCokernel
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicCarryClasses

/-!
# Different actual degrees for inclusion and reduction on C3

The H1 inclusion is evaluated on a native additive character. Reduction
annihilates every native H1 cocycle because its values are three-torsion.
The H2 reduction is evaluated on the already-constructed native carry class.
Its nonzero value is earned from the actual boundary norm and the concrete
coefficient cokernel; no cohomology chart is supplied as a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology.CyclicThree

abbrev AThree : Rep ℤ Group := (Rep.trivialFunctor ℤ Group).obj CoefficientThree
abbrev ANine : Rep ℤ Group := (Rep.trivialFunctor ℤ Group).obj CoefficientNine

abbrev inclusionRep : AThree ⟶ ANine := (Rep.trivialFunctor ℤ Group).map inclusion
abbrev reductionRep : ANine ⟶ AThree := (Rep.trivialFunctor ℤ Group).map reduction

def exponentCharacter : Additive Group →+ ZMod 3 where
  toFun g := g.toMul.toAdd
  map_zero' := rfl
  map_add' _ _ := rfl

def unitCocycleThree : cocycles₁ AThree :=
  (cocycles₁IsoOfIsTrivial AThree).inv exponentCharacter

def tripleCocycleNine : cocycles₁ ANine :=
  (cocycles₁IsoOfIsTrivial ANine).inv
    (inclusion.hom.toAddMonoidHom.comp exponentCharacter)

def unitH1Three : H1 AThree := H1π AThree unitCocycleThree
def tripleH1Nine : H1 ANine := H1π ANine tripleCocycleNine

lemma inclusion_unitCocycle :
    mapCocycles₁ (MonoidHom.id Group) inclusionRep unitCocycleThree = tripleCocycleNine := by
  apply Subtype.ext
  funext g
  change inclusion.hom (exponentCharacter (Additive.ofMul g)) =
    inclusion.hom (exponentCharacter (Additive.ofMul g))
  rfl

/-- The actual inclusion carries class one to the class of coefficient three. -/
lemma inclusion_H1_unit :
    map (MonoidHom.id Group) inclusionRep 1 unitH1Three = tripleH1Nine := by
  have hp := congrArg
    (fun f : ModuleCat.of ℤ (cocycles₁ AThree) ⟶ H1 ANine => f.hom unitCocycleThree)
    (H1π_comp_map (MonoidHom.id Group) inclusionRep)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, inclusion_unitCocycle,
    unitH1Three, tripleH1Nine] using hp

lemma unitH1Three_reader :
    (H1IsoOfIsTrivial AThree).hom unitH1Three (Additive.ofMul generator) = (1 : ZMod 3) := by
  rw [unitH1Three, H1IsoOfIsTrivial_H1π_apply_apply]
  rfl

lemma tripleH1Nine_reader :
    (H1IsoOfIsTrivial ANine).hom tripleH1Nine (Additive.ofMul generator) = (3 : ZMod 9) := by
  rw [tripleH1Nine, H1IsoOfIsTrivial_H1π_apply_apply]
  change inclusion.hom (1 : ZMod 3) = (3 : ZMod 9)
  exact inclusion_one

lemma tripleH1Nine_ne_zero : tripleH1Nine ≠ 0 := by
  intro hz
  have h := congrArg
    (fun x : H1 ANine => (H1IsoOfIsTrivial ANine).hom x (Additive.ofMul generator)) hz
  rw [tripleH1Nine_reader, map_zero] at h
  exact (by decide : (3 : ZMod 9) ≠ 0) h

/-- All C3 characters in ℤ/9 are killed by the actual reduction map. -/
lemma reduction_mapCocycles₁_zero : mapCocycles₁ (MonoidHom.id Group) reductionRep = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext g
  let χ : Additive Group →+ ZMod 9 := (cocycles₁IsoOfIsTrivial ANine).hom z
  have hg : (3 : ℕ) • Additive.ofMul g = 0 := by
    change (3 : ℕ) • g.toAdd = 0
    norm_num [nsmul_eq_mul]
  have ht : (3 : ℕ) • χ (Additive.ofMul g) = 0 := by
    rw [← χ.map_nsmul (Additive.ofMul g) 3, hg, map_zero]
  have hz : (3 : ℕ) • z g = 0 := by
    change (3 : ℕ) • χ (Additive.ofMul g) = 0
    exact ht
  change reduction.hom (z g) = 0
  exact reduction_three_torsion (z g) hz

/-- Reduction on actual H1 is zero, before any rank-one transport. -/
lemma reduction_H1_zero : map (MonoidHom.id Group) reductionRep 1 = 0 := by
  apply (cancel_epi (H1π ANine)).1
  rw [H1π_comp_map, reduction_mapCocycles₁_zero, zero_comp, comp_zero]

/-- The native carry has precisely one unit in the three-term norm. -/
lemma carry_three_norm (V : ModuleCat.{0} ℤ) (v : V) :
    threeCochainNorm V generator (cyclicCarryCocycle (k := ℤ) 3 v).val = v := by
  norm_num [threeCochainNorm, generator, cyclicCarryCocycle]

lemma carry_H2_norm_reader (V : ModuleCat.{0} ℤ) (v : V) :
    ((threeNormH2 V generator generator_cube).hom (cyclicCarryClass (k := ℤ) 3 v)).down =
      (ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom v := by
  simpa only [cyclicCarryClass, carry_three_norm] using
    threeNormH2_π_apply V generator generator_cube (cyclicCarryCocycle (k := ℤ) 3 v)

lemma threeQuotient_unit_ne_zero :
    (ModuleCat.cokernelCocone (threeCoefficientMap CoefficientThree)).π.hom
      (1 : ZMod 3) ≠ 0 := by
  intro h
  change (Submodule.Quotient.mk (1 : ZMod 3) :
    ZMod 3 ⧸ (threeCoefficientMap CoefficientThree).hom.range) = 0 at h
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero
    (p := (threeCoefficientMap CoefficientThree).hom.range) (x := (1 : ZMod 3))).mp h
  have hz : (threeCoefficientMap CoefficientThree).hom x = 0 := by
    change (3 : ℕ) • x = 0
    norm_num [nsmul_eq_mul]
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (hx.symm.trans hz)

/-- Nonzero H2 is earned from the concrete norm quotient, rather than an input chart. -/
lemma carry_H2_three_ne_zero : cyclicCarryClass (k := ℤ) 3 (1 : ZMod 3) ≠ 0 := by
  intro h
  have hz := congrArg
    (fun x : H2 AThree => ((threeNormH2 CoefficientThree generator generator_cube).hom x).down) h
  have hr := carry_H2_norm_reader CoefficientThree (1 : ZMod 3)
  have hzero :
      ((threeNormH2 CoefficientThree generator generator_cube).hom
        (cyclicCarryClass (k := ℤ) 3 (1 : ZMod 3))).down = 0 := by
    simpa only [map_zero] using hz
  exact threeQuotient_unit_ne_zero (hr.symm.trans hzero)

/-- The actual H2 reduction sends the carry class one to the carry class one. -/
lemma reduction_H2_carry :
    map (MonoidHom.id Group) reductionRep 2 (cyclicCarryClass (k := ℤ) 3 (1 : ZMod 9)) =
      cyclicCarryClass (k := ℤ) 3 (1 : ZMod 3) := by
  have h := cyclicCarryClass_coefficient (k := ℤ) 3 reductionRep (1 : ZMod 9)
  simpa only [reductionRep, Rep.trivialFunctor_map_hom, reduction_intCast, Int.cast_one] using h

lemma reduction_H2_ne_zero : map (MonoidHom.id Group) reductionRep 2 ≠ 0 := by
  intro h
  have hz := congrArg
    (fun f : H2 ANine ⟶ H2 AThree => f.hom (cyclicCarryClass (k := ℤ) 3 (1 : ZMod 9))) h
  have hv : cyclicCarryClass (k := ℤ) 3 (1 : ZMod 3) = 0 := by
    simpa only [reduction_H2_carry, ModuleCat.hom_zero, LinearMap.zero_apply] using hz
  exact carry_H2_three_ne_zero hv

end groupCohomology.CyclicThree
