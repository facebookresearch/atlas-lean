/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Cycles
public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.OrdinaryPushout

/-!
# Source-kernel cycles and the ordinary-pushout comparison

A source cycle in degree n+1 whose image under the signed span vanishes
gives a pure shifted-source cycle in the cone in degree n. Its actual
Mayer–Vietoris boundary is minus its source homology class. The ordinary
pushout comparison kills this cone class because its native descendant
has zero shifted-source component.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)
variable {A : C} (n : ℤ) (a : A ⟶ X.X (n + 1))
  (ha : a ≫ (signedSpanMap f g).f (n + 1) = 0)
  (hd : a ≫ X.d (n + 1) (n + 2) = 0)

/-- A closed source representative in the kernel of the span gives a
closed representative in the cone one degree earlier. -/
theorem sourceRepresentative_closed :
    (a ≫ (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega)) ≫
      (obj f g).d n (n + 1) = 0 := by
  rw [Category.assoc,
    mappingCone.inl_v_d _ (n + 1) n (n + 2) (by omega) (by omega),
    Preadditive.comp_sub]
  simp only [← Category.assoc, ha, hd, zero_comp, sub_self]

/-- The actual cycle map represented by the pure shifted-source coordinate. -/
def sourceCycle : A ⟶ (obj f g).cycles n :=
  (obj f g).liftCycles
    (a ≫ (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega))
    (n + 1) (by simp) (sourceRepresentative_closed f g n a ha hd)

@[reassoc (attr := simp)]
theorem sourceCycle_i : sourceCycle f g n a ha hd ≫ (obj f g).iCycles n =
    a ≫ (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega) := by
  simp [sourceCycle]

/-- The source-kernel cycle maps to minus the source cycle under the
short-complex coordinates of the actual boundary. -/
@[reassoc]
theorem sourceCycle_cyclesMap :
    sourceCycle f g n a ha hd ≫ ShortComplex.cyclesMap (boundaryShortComplexMap f g n) =
      -(X.liftCycles a (n + 2) (by simp) hd) := by
  apply (cancel_mono (X.iCycles (n + 1))).1
  rw [Category.assoc, cycles_boundary_middle]
  simp [sourceCycle, Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp,
    HomologicalComplex.liftCycles_i, mappingCone.inl_v_fst_v]

/-- The formula holds on genuine homology classes, with the native minus sign. -/
@[reassoc]
theorem sourceCycle_boundary :
    sourceCycle f g n a ha hd ≫ (obj f g).homologyπ n ≫ boundary f g n =
      -(X.liftCycles a (n + 2) (by simp) hd ≫ X.homologyπ (n + 1)) := by
  rw [cycles_boundary, sourceCycle_cyclesMap_assoc, Preadditive.neg_comp]

/-- The ordinary pushout comparison has no shifted-source component. -/
@[reassoc (attr := simp)]
theorem inl_comparison_f (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl (signedSpanMap f g)).v i j hij ≫ (comparison f g).f j = 0 :=
  mappingCone.inl_v_descShortComplex_f (ordinarySequence f g) i j hij

/-- Pure source-kernel classes disappear in the ordinary pushout, even when
the actual Mayer–Vietoris boundary detects them. -/
@[reassoc]
theorem sourceCycle_comparison :
    sourceCycle f g n a ha hd ≫ (obj f g).homologyπ n ≫
      HomologicalComplex.homologyMap (comparison f g) n = 0 := by
  rw [HomologicalComplex.homologyπ_naturality]
  have h : sourceCycle f g n a ha hd ≫
      HomologicalComplex.cyclesMap (comparison f g) n = 0 := by
    apply (cancel_mono ((pushout f g).iCycles n)).1
    rw [Category.assoc, HomologicalComplex.cyclesMap_i]
    simp [Category.assoc, sourceCycle_i]
  rw [← Category.assoc, h, zero_comp]

end CochainComplex.HomotopyPushout
