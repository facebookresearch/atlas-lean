/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualFunctors

/-!
# Actual left-kernel correction and joint homology detection

The restricted right map on the actual left kernel detects exactly the joint
map's injectivity. Its surjectivity is an original source-cycle lifting
condition with left boundary image. When original left target-cycle lifts are
also available, these actual left-kernel corrections give one shared source
lift, characterizing joint homology surjectivity constructively.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual joint map is injective exactly when the right map detects
the original left kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, a joint-killed source difference
belongs to `ker F_H`; injectivity of its actual restricted right map then kills that difference.

Source: original two-target coordinates and native actual source-kernel differences.
-/
theorem jointExactHomologyLinearMap_injective_iff_rightKernel :
    Function.Injective (jointExactHomologyLinearMap F G r S m) ↔
      Function.Injective (jointExactHomologyRightKernelMap F G r S m) := by
  constructor
  · intro hj x y hxy
    apply Subtype.ext
    apply hj
    exact Prod.ext (x.property.trans y.property.symm) hxy
  · intro hr h h' hh'
    have hf := congrArg Prod.fst hh'
    have hg := congrArg Prod.snd hh'
    have hk : exactCoefficientHomologyLinearMap F r S m (h - h') = 0 := by
      rw [map_sub, hf, sub_self]
    have hz : jointExactHomologyRightKernelMap F G r S m
        (⟨h - h', hk⟩ : (exactCoefficientHomologyLinearMap F r S m).ker) = 0 := by
      change exactCoefficientHomologyLinearMap G r S m (h - h') = 0
      rw [map_sub, hg, sub_self]
    have he := hr (hz.trans (map_zero (jointExactHomologyRightKernelMap F G r S m)).symm)
    have hv : h - h' = 0 := congrArg Subtype.val he
    exact sub_eq_zero.mp hv

/-- **Restricted-right surjectivity is original right cycle lifting with left boundary image.**
For coefficient ring `A`, actual `F,G,r,S,m`, every actual right target cycle
must be corrected by one original source cycle whose actual left image is a boundary.

Source: actual restricted-kernel source vectors and original source/target cycle representatives.
-/
theorem jointExactHomologyRightKernelMap_surjective_iff :
    Function.Surjective (jointExactHomologyRightKernelMap F G r S m) ↔
      ∀ z : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m,
        ∃ x : coefficientCycles r S m,
          exactCoefficientCycleLinearMap F r S m x ∈
              coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
            z - exactCoefficientCycleLinearMap G r S m x ∈
              coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m := by
  constructor
  · intro hr z
    obtain ⟨h, hh⟩ := hr
      ((coefficientCycleClass (r.map G) (S.map (exactCoefficientFunctor G)) m).hom z)
    obtain ⟨x, hx⟩ := coefficientCycleClass_surjective r S m h.val
    refine ⟨x, ?_, ?_⟩
    · apply (exactCoefficientHomologyLinearMap_class_zero_iff F r S m x).mp
      rw [hx]
      exact h.property
    · apply (coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z _).mp
      exact hh.symm.trans ((congrArg (exactCoefficientHomologyLinearMap G r S m) hx).symm.trans
        (exactCoefficientHomologyLinearMap_class G r S m x))
  · intro hlift y
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective (r.map G)
      (S.map (exactCoefficientFunctor G)) m y
    obtain ⟨x, hx, hx'⟩ := hlift z
    refine ⟨⟨(coefficientCycleClass r S m).hom x,
      (exactCoefficientHomologyLinearMap_class_zero_iff F r S m x).mpr hx⟩, ?_⟩
    exact (exactCoefficientHomologyLinearMap_class G r S m x).trans
      (((coefficientCycleClass_eq_iff (r.map G) (S.map (exactCoefficientFunctor G)) m z _).mpr
        hx').symm.trans hz)

variable (hlift : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
  ∃ x : coefficientCycles r S m,
    z - exactCoefficientCycleLinearMap F r S m x ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)

include hlift

/-- **Original left cycle lifts make joint surjectivity equivalent to actual
left-kernel corrections.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, first lift the left target
coordinate, then correct its right residual by a source vector killed by the left comparison.

Source: earned left homology surjectivity and actual restricted-right source corrections.
-/
theorem jointExactHomologyLinearMap_surjective_iff_rightKernel :
    Function.Surjective (jointExactHomologyLinearMap F G r S m) ↔
      Function.Surjective (jointExactHomologyRightKernelMap F G r S m) := by
  constructor
  · intro hj y
    obtain ⟨h, hh⟩ := hj (0, y)
    refine ⟨⟨h, congrArg Prod.fst hh⟩, ?_⟩
    exact congrArg Prod.snd hh
  · intro hr p
    obtain ⟨h, hh⟩ := jointExactHomologyLeftMap_surjective F r S m hlift p.1
    obtain ⟨k, hk⟩ := hr (p.2 - exactCoefficientHomologyLinearMap G r S m h)
    refine ⟨h + k.val, ?_⟩
    apply Prod.ext
    · change exactCoefficientHomologyLinearMap F r S m (h + k.val) = p.1
      rw [map_add, k.property, add_zero, hh]
    · change exactCoefficientHomologyLinearMap G r S m (h + k.val) = p.2
      rw [map_add]
      change exactCoefficientHomologyLinearMap G r S m h +
        jointExactHomologyRightKernelMap F G r S m k = p.2
      rw [hk, add_comm, sub_add_cancel]

/-- **Under original left cycle lifts, joint surjectivity is the actual
right correction criterion.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, right target cycle classes
must lift through source cycles with left boundary image; this supplies a shared original lift.

Source: actual left-kernel correction surjectivity and its earned original cycle criterion.
-/
theorem jointExactHomologyLinearMap_surjective_iff_cycle_correction :
    Function.Surjective (jointExactHomologyLinearMap F G r S m) ↔
      ∀ z : coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m,
        ∃ x : coefficientCycles r S m,
          exactCoefficientCycleLinearMap F r S m x ∈
              coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m ∧
            z - exactCoefficientCycleLinearMap G r S m x ∈
              coefficientBoundaries (r.map G) (S.map (exactCoefficientFunctor G)) m :=
  (jointExactHomologyLinearMap_surjective_iff_rightKernel F G r S m hlift).trans
    (jointExactHomologyRightKernelMap_surjective_iff F G r S m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
