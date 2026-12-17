/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetKernelCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientInterchange
public import MathlibExtTest.Homology.NativeInfinityTargetCoherenceModSixTests

/-!
# **Nonidentity coefficient interchange on the integral residue model**

The established \(\mathbb Z\)-module \(\mathbb Z/6\mathbb Z\) supplies a
nonidentity coefficient transformation and a nonidentity source morphism.
Both orders of their infinity maps agree and have readout multiplication by
four. Replacing the coefficient by three gives zero in both orders.
The coefficient-two maps also remain nonzero at every finite cycle stage.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.SpectralSequence.NativeInfinityTargetInterchangeModSix

open CategoryTheory.SpectralSequence.NativeInfinityModSix
open CategoryTheory.SpectralSequence.NativeInfinityExactForgetModSix
open CategoryTheory.SpectralSequence.NativeInfinityTargetCoherenceModSix

local instance : coefficientForget.Additive where
  map_add {X Y} {f g} := rfl

/-- Coefficient three acts on the same forgetful functor and all its coefficient objects. -/
def coefficientThree : coefficientForget ⟶ coefficientForget := (3 : ℤ) • 𝟙 _

/-- First apply the original source morphism, then the coefficient transformation. -/
def sourceThenCoefficient :
    nativeInfinityPage mappedOriginalSequence 0 ⟶ nativeInfinityPage mappedOriginalSequence 0 :=
  nativeInfinityMap (coefficientForget.mapSpectralSequenceMap originalTwoMap) 0 ≫
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0

/-- First apply the coefficient transformation, then the original source morphism. -/
def coefficientThenSource :
    nativeInfinityPage mappedOriginalSequence 0 ⟶ nativeInfinityPage mappedOriginalSequence 0 :=
  nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 ≫
    nativeInfinityMap (coefficientForget.mapSpectralSequenceMap originalTwoMap) 0

/-- The two original routes agree by coefficient-morphism interchange. -/
theorem sourceThenCoefficient_eq : sourceThenCoefficient = coefficientThenSource :=
  nativeInfinityCoefficient_interchange coefficientTwo originalTwoMap 0

/-- Coefficient two is a nonidentity natural transformation on the original functor. -/
theorem coefficientTwo_ne_id : coefficientTwo ≠ 𝟙 coefficientForget := by
  intro h
  have h₁ := congrArg
    (fun τ : coefficientForget ⟶ coefficientForget => (τ.app coefficient).hom (1 : ZMod 6)) h
  change (2 : ℤ) • (1 : ZMod 6) = 1 at h₁
  norm_num at h₁

/-- The first route has the original twice-composed scalar-two readout. -/
@[reassoc]
theorem sourceThenCoefficient_readout :
    sourceThenCoefficient ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo ≫ coefficientForget.map scalarTwo := by
  dsimp only [sourceThenCoefficient]
  rw [coefficientTwo_nativeMap]
  change (nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0) ≫
    mappedReadout.hom = _
  rw [Category.assoc, mappedTwoMap_readout, ← Category.assoc, mappedTwoMap_readout]
  simp only [Category.assoc]

/-- The second route retains the same actual coefficient readout. -/
@[reassoc]
theorem coefficientThenSource_readout :
    coefficientThenSource ≫ mappedReadout.hom =
      mappedReadout.hom ≫ coefficientForget.map scalarTwo ≫ coefficientForget.map scalarTwo := by
  rw [← sourceThenCoefficient_eq, sourceThenCoefficient_readout]

/-- The source-coefficient route is nonzero, detected by the residue class of one. -/
theorem sourceThenCoefficient_ne_zero : sourceThenCoefficient ≠ 0 := by
  intro h
  have hs : coefficientForget.map scalarTwo ≫ coefficientForget.map scalarTwo = 0 := by
    apply (cancel_epi mappedReadout.hom).1
    have hπ := sourceThenCoefficient_readout
    rw [h, zero_comp] at hπ
    simpa only [Category.assoc, comp_zero] using hπ.symm
  have h₁ := congrArg
    (fun f : coefficientForget.obj coefficient ⟶ coefficientForget.obj coefficient =>
      f.hom (1 : ZMod 6)) hs
  change (2 : ℤ) • ((2 : ℤ) • (1 : ZMod 6)) = 0 at h₁
  norm_num at h₁

/-- The composite route remains nonmonic because its original first factor is nonmonic. -/
theorem sourceThenCoefficient_not_mono : ¬ Mono sourceThenCoefficient := by
  intro h
  haveI : Mono (nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0) := by
    simpa only [sourceThenCoefficient, coefficientTwo_nativeMap] using h
  haveI : Mono (nativeInfinityMap mappedTwoMap 0) :=
    ⟨fun {Z} f g w => (cancel_mono
      (nativeInfinityMap mappedTwoMap 0 ≫ nativeInfinityMap mappedTwoMap 0)).1
        (by simpa only [Category.assoc] using
          congrArg (fun t => t ≫ nativeInfinityMap mappedTwoMap 0) w)⟩
  exact mappedTwoMap_not_mono inferInstance

/-- Every coefficient readout uses the original comparison and the same residue object. -/
@[reassoc]
theorem coefficient_readout (τ : coefficientForget ⟶ coefficientForget) :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ originalSequence) 0 ≫
        mappedReadout.hom = mappedReadout.hom ≫ τ.app coefficient := by
  simpa only [mappedReadout, infinityComparison, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using
    nativeTargetInfinityIso_coefficient_readout τ originalSequence 0 infinityReadout.hom

/-- First apply the same source morphism, then coefficient three. -/
def sourceThenThree :
    nativeInfinityPage mappedOriginalSequence 0 ⟶ nativeInfinityPage mappedOriginalSequence 0 :=
  nativeInfinityMap (coefficientForget.mapSpectralSequenceMap originalTwoMap) 0 ≫
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientThree originalSequence) 0

/-- First apply coefficient three, then the same source morphism. -/
def threeThenSource :
    nativeInfinityPage mappedOriginalSequence 0 ⟶ nativeInfinityPage mappedOriginalSequence 0 :=
  nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientThree originalSequence) 0 ≫
    nativeInfinityMap (coefficientForget.mapSpectralSequenceMap originalTwoMap) 0

/-- The two orders retain the canonical interchange square for coefficient three. -/
theorem sourceThenThree_eq : sourceThenThree = threeThenSource :=
  nativeInfinityCoefficient_interchange coefficientThree originalTwoMap 0

/-- The original source followed by coefficient three has zero readout on the residue object. -/
theorem sourceThenThree_zero : sourceThenThree = 0 := by
  have hs : coefficientForget.map scalarTwo ≫ coefficientThree.app coefficient = 0 := by
    ext x
    change (3 : ℤ) • ((2 : ℤ) • (x : ZMod 6)) = 0
    norm_num [smul_smul, zsmul_eq_mul]
  apply (cancel_mono mappedReadout.hom).1
  change (nativeInfinityMap mappedTwoMap 0 ≫
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans coefficientThree originalSequence) 0) ≫
      mappedReadout.hom = 0 ≫ mappedReadout.hom
  rw [Category.assoc, coefficient_readout, ← Category.assoc, mappedTwoMap_readout,
    Category.assoc, hs, comp_zero, zero_comp]

/-- The reverse coefficient-source order has the same zero map. -/
theorem threeThenSource_zero : threeThenSource = 0 := by
  rw [← sourceThenThree_eq, sourceThenThree_zero]

/-- Coefficient two gives a nonzero map on every actual finite cycle stage. -/
theorem coefficientTwo_finite_cycles_ne_zero (k : ℕ) :
    nativeCyclesMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 k ≠
      0 := by
  intro h
  have hπ := nativeFinitePageProjection_naturality
    (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 k
  rw [h, zero_comp] at hπ
  change 0 = nativeFinitePageProjection mappedOriginalSequence 0 k ≫
    (2 : ℤ) • 𝟙 (coefficientForget.obj coefficient) at hπ
  have hs : (2 : ℤ) • 𝟙 (coefficientForget.obj coefficient) = 0 := by
    apply (cancel_epi (nativeFinitePageProjection mappedOriginalSequence 0 k)).1
    change nativeFinitePageProjection mappedOriginalSequence 0 k ≫
        (2 : ℤ) • 𝟙 (coefficientForget.obj coefficient) =
      nativeFinitePageProjection mappedOriginalSequence 0 k ≫ 0
    simpa only [comp_zero] using hπ.symm
  have h₁ := congrArg
    (fun f : coefficientForget.obj coefficient ⟶ coefficientForget.obj coefficient =>
      f.hom (1 : ZMod 6)) hs
  change (2 : ℤ) • (1 : ZMod 6) = 0 at h₁
  norm_num at h₁

example : sourceThenCoefficient = coefficientThenSource := sourceThenCoefficient_eq

example : sourceThenCoefficient ≠ 0 := sourceThenCoefficient_ne_zero

example : ¬ Mono sourceThenCoefficient := sourceThenCoefficient_not_mono

example : sourceThenThree = 0 := sourceThenThree_zero

example : threeThenSource = 0 := threeThenSource_zero

example (k : ℕ) :
    nativeCyclesMap (Functor.mapSpectralSequenceNatTrans coefficientTwo originalSequence) 0 k ≠
      0 := coefficientTwo_finite_cycles_ne_zero k

end CategoryTheory.SpectralSequence.NativeInfinityTargetInterchangeModSix
