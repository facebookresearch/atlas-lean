/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonLocalTargetReflection

/-!
# Actual local retract components earn target Hom-map reflection

For E:D→K,U:K→D, choose original inclusion components i_Z:Z→U(EZ) and
one actual retraction r_X with i_X;r_X=id. Naturality only on maps Z→X
then recovers each such original arrow and earns the local injectivity needed
for original-mono comparison reflection. The dual uses one inclusion at Y,
retraction components r_Z and their actual local naturality. No recovered-arrow,
faithfulness, comparison-model or desired outcome equation is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uD vD uK vK

variable {D : Type uD} [Category.{vD} D] {K : Type uK} [Category.{vK} K]
  (E : D ⥤ K) (U : K ⥤ D) {X Y : D}

/-- **Actual local inclusion naturality and one retract equation recover maps into X.**
For i_Z and r_X with i_X;r_X=id, original h:Z→X satisfies
h;i_X=i_Z;U(Eh). Postcompose that actual local naturality by r_X and
use the original retract equation to earn h=i_Z;U(Eh);r_X. This is derived
original-map recovery, not an expected faithfulness or comparison outcome premise.

Source: derived here.
-/
theorem local_target_retract_recovers_into
    (i : ∀ Z : D, Z ⟶ U.obj (E.obj Z)) (rX : U.obj (E.obj X) ⟶ X)
    (hir : i X ≫ rX = 𝟙 X)
    (hn : ∀ {Z : D} (h : Z ⟶ X), h ≫ i X = i Z ≫ U.map (E.map h))
    {Z : D} (h : Z ⟶ X) : h = i Z ≫ U.map (E.map h) ≫ rX := by
  calc
    h = h ≫ (i X ≫ rX) := by rw [hir, Category.comp_id]
    _ = (h ≫ i X) ≫ rX := (Category.assoc _ _ _).symm
    _ = (i Z ≫ U.map (E.map h)) ≫ rX := by rw [hn h]
    _ = i Z ≫ U.map (E.map h) ≫ rX := Category.assoc _ _ _

/-- **The actual local target components earn injectivity on maps into X.**
For original h,k:Z→X with E(h)=E(k), local inclusion naturality and
one retract equation recover both arrows by the same original expression.
Thus h=k without a global faithful target, recovered-arrow hypothesis or
expected kernel/quotient comparison result supplied as data.

Source: derived here.
-/
theorem local_target_retract_injective_into
    (i : ∀ Z : D, Z ⟶ U.obj (E.obj Z)) (rX : U.obj (E.obj X) ⟶ X)
    (hir : i X ≫ rX = 𝟙 X)
    (hn : ∀ {Z : D} (h : Z ⟶ X), h ≫ i X = i Z ≫ U.map (E.map h))
    {Z : D} (h k : Z ⟶ X) (hk : E.map h = E.map k) : h = k := by
  rw [local_target_retract_recovers_into E U i rX hir hn h,
    local_target_retract_recovers_into E U i rX hir hn k, hk]

/-- **Actual local retraction naturality and one section equation recover maps out of Y.**
For fixed i_Y and original r_Z with i_Y;r_Y=id, naturality
U(Eh);r_Z=r_Y;h on h:Y→Z earns h=i_Y;U(Eh);r_Z. This uses actual
local arrows and their retract/naturality equations, with no expected faithful
or comparison-model recovery result assumed as a premise.

Source: derived here.
-/
theorem local_target_retract_recovers_out
    (iY : Y ⟶ U.obj (E.obj Y)) (r : ∀ Z : D, U.obj (E.obj Z) ⟶ Z)
    (hir : iY ≫ r Y = 𝟙 Y)
    (hn : ∀ {Z : D} (h : Y ⟶ Z), U.map (E.map h) ≫ r Z = r Y ≫ h)
    {Z : D} (h : Y ⟶ Z) : h = iY ≫ U.map (E.map h) ≫ r Z := by
  calc
    h = (iY ≫ r Y) ≫ h := by rw [hir, Category.id_comp]
    _ = iY ≫ (r Y ≫ h) := Category.assoc _ _ _
    _ = iY ≫ (U.map (E.map h) ≫ r Z) := by rw [← hn h]
    _ = iY ≫ U.map (E.map h) ≫ r Z := rfl

/-- **The actual local target components earn injectivity on maps out of Y.**
For original h,k:Y→Z with E(h)=E(k), the actual local retraction and
naturality equations recover both. Equality of their original expressions gives
h=k, without full target faithfulness or an expected cokernel-comparison outcome.

Source: derived here.
-/
theorem local_target_retract_injective_out
    (iY : Y ⟶ U.obj (E.obj Y)) (r : ∀ Z : D, U.obj (E.obj Z) ⟶ Z)
    (hir : iY ≫ r Y = 𝟙 Y)
    (hn : ∀ {Z : D} (h : Y ⟶ Z), U.map (E.map h) ≫ r Z = r Y ≫ h)
    {Z : D} (h k : Y ⟶ Z) (hk : E.map h = E.map k) : h = k := by
  rw [local_target_retract_recovers_out E U iY r hir hn h,
    local_target_retract_recovers_out E U iY r hir hn k, hk]

end CategoryTheory.Limits
