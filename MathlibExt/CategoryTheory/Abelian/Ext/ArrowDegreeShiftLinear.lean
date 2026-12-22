/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowDegreeShift
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Linear coordinates for the vertex Ext degree shift

For a ring `R` and an `R`-linear abelian category, the actual vertex Ext
degree-shift comparison is `R`-linear. The exact source-evaluation
adjunction gives the native linear Ext comparison; composing with the
actual connecting class preserves scalar multiplication.

Commutativity of `R` is unnecessary: the proof uses native scalar laws
for a fixed Ext composition rather than the packaged bilinear map.
The underlying additive equivalence is the existing `degreeShiftEquiv`,
so its naturality and literal-extension normalization also apply here.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComposableArrows Abelian
open scoped ZeroObject

universe u v e e' t

namespace CategoryTheory.ArrowVertex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The source-vertex functor preserves scalar multiplication componentwise. -/
instance source_linear (R : Type t) [Semiring R] [Linear R C] :
    (source C).Linear R where
  map_smul f r := by
    apply ComposableArrows.hom_ext₁
    · change r • f = r • f
      rfl
    · change (0 : (0 : C) ⟶ 0) = r • (0 : (0 : C) ⟶ 0)
      exact (smul_zero r).symm

variable (R : Type t) [Ring R] [Linear R C]
  [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

private theorem inverse_degreeShift_smul (A B : C) (n : ℕ)
    (r : R) (x : Ext.{e} A B n) :
    (degreeShiftEquiv A B n).symm (r • x) =
      r • (degreeShiftEquiv A B n).symm x := by
  change (baseSourceExtEquiv A B n (r • x)).comp
      (sequence_shortExact C B).extClass rfl =
    r • (baseSourceExtEquiv A B n x).comp (sequence_shortExact C B).extClass rfl
  have hr := ((evalSourceAdjunction C).extLinearEquiv R).map_smul r x
  change baseSourceExtEquiv A B n (r • x) = r • baseSourceExtEquiv A B n x at hr
  rw [hr, Ext.smul_comp]

/-- The actual Ext degree-shift coordinate is linear over any ring for
which the abelian category is linear, with the two Ext universes independent. -/
def degreeShiftLinearEquiv (A B : C) (n : ℕ) :
    Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1) ≃ₗ[R] Ext.{e} A B n where
  toAddEquiv := degreeShiftEquiv A B n
  map_smul' r z := by
    apply (degreeShiftEquiv A B n).symm.injective
    simpa only [AddEquiv.symm_apply_apply] using
      (inverse_degreeShift_smul R A B n r (degreeShiftEquiv A B n z)).symm

end CategoryTheory.ArrowVertex
