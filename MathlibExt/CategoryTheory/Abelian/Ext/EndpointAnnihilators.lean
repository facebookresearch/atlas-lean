/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Endpoint annihilators of Ext

Let `C` be an `R`-linear abelian category with Ext groups, where `R` is a
ring. The annihilators of the endomorphism modules of `X` and `Y` both
annihilate every group `Ext X Y n`. Their sum therefore lies in the
annihilator of that Ext module.

More generally, if ideals annihilate the two endpoint endomorphism
modules and their sum is the whole ring, every Ext group between those
endpoints is zero. The ring, category object, category morphism and Ext
carrier universes are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe t u v w

namespace CategoryTheory.Abelian.Ext

variable {R : Type t} [Ring R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{w} C]

/-- The sum of the endpoint endomorphism-module annihilators kills every degree of
Ext. The source action is scalar precomposition with the identity, and the target
action is scalar postcomposition with the identity. -/
theorem end_annihilators_sup_le (X Y : C) (n : ℕ) :
    Module.annihilator R (X ⟶ X) ⊔ Module.annihilator R (Y ⟶ Y) ≤
      Module.annihilator R (Ext.{w} X Y n) := by
  refine sup_le ?_ ?_
  · intro r hr
    apply Module.mem_annihilator.mpr
    intro x
    have hrX : r • (𝟙 X) = 0 := (Module.mem_annihilator.mp hr) (𝟙 X)
    have hx : (mk₀ (r • 𝟙 X)).comp x (zero_add n) = 0 := by
      rw [hrX, mk₀_zero, zero_comp]
    simpa only [mk₀_smul, smul_comp, mk₀_id_comp] using hx
  · intro r hr
    apply Module.mem_annihilator.mpr
    intro x
    have hrY : r • (𝟙 Y) = 0 := (Module.mem_annihilator.mp hr) (𝟙 Y)
    rw [smul_eq_comp_mk₀ x r, hrY, mk₀_zero, comp_zero]

/-- If ideals annihilate the endpoint endomorphism modules and their sum is the
whole ring, every Ext group between the endpoints is a zero group. -/
theorem subsingleton_of_endpoint_ideals_sup_eq_top {X Y : C} (I J : Ideal R)
    (hI : I ≤ Module.annihilator R (X ⟶ X))
    (hJ : J ≤ Module.annihilator R (Y ⟶ Y)) (hIJ : I ⊔ J = ⊤) (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) := by
  apply (Module.annihilator_eq_top_iff (R := R) (M := Ext.{w} X Y n)).mp
  apply top_le_iff.mp
  rw [← hIJ]
  exact (sup_le_sup hI hJ).trans (end_annihilators_sup_le X Y n)

end CategoryTheory.Abelian.Ext
