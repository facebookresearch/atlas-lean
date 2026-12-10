/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.GradedComposition
public import Mathlib.Algebra.Module.Hom

/-!
# Native graded Ext coefficient actions

All self-Ext degrees act on finite sums of Ext classes, with target
endomorphisms on the left and source endomorphisms on the right.
The two actions commute, composition is balanced, and the grade-zero
restriction agrees with the existing native action by object endomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe w v u r

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (X Y : C)

/-- Native self-Ext of the target acts by total postcomposition. -/
def targetAction : GradedEnd Y →+* AddMonoid.End (Total X Y) where
  toFun r := totalCompHom.flip r
  map_zero' := by ext x; exact totalComp_zero x
  map_one' := by ext x; rw [gradedEnd_one]; exact totalComp_id x
  map_add' r s := by ext x; exact totalComp_add x r s
  map_mul' r s := by
    ext x
    change totalComp x (r * s) = totalComp (totalComp x s) r
    rw [gradedEnd_mul]
    exact (totalComp_assoc x s r).symm

/-- The opposite of native self-Ext of the source acts by total precomposition. -/
def sourceAction : (GradedEnd X)ᵐᵒᵖ →+* AddMonoid.End (Total X Y) where
  toFun r := totalCompHom r.unop
  map_zero' := by ext x; exact zero_totalComp x
  map_one' := by ext x; rw [gradedEnd_one]; exact id_totalComp x
  map_add' r s := by ext x; exact add_totalComp r.unop s.unop x
  map_mul' r s := by
    ext x
    change totalComp (s.unop * r.unop) x = totalComp r.unop (totalComp s.unop x)
    rw [gradedEnd_mul]
    exact totalComp_assoc r.unop s.unop x

@[simp]
theorem targetAction_apply (r : GradedEnd Y) (x : Total X Y) :
    targetAction X Y r x = totalComp x r := rfl

@[simp]
theorem sourceAction_apply (r : (GradedEnd X)ᵐᵒᵖ) (x : Total X Y) :
    sourceAction X Y r x = totalComp r.unop x := rfl

/-- The target action supplies an ordinary module by native restriction of scalars. -/
def targetModule : Module (GradedEnd Y) (Total X Y) := Module.compHom _ (targetAction X Y)

/-- The source action supplies an ordinary right module by native restriction of scalars. -/
def sourceModule : Module (GradedEnd X)ᵐᵒᵖ (Total X Y) := Module.compHom _ (sourceAction X Y)

theorem targetModule_smul (r : GradedEnd Y) (x : Total X Y) :
    letI := targetModule X Y
    r • x = totalComp x r := rfl

theorem sourceModule_smul (r : (GradedEnd X)ᵐᵒᵖ) (x : Total X Y) :
    letI := sourceModule X Y
    r • x = totalComp r.unop x := rfl

/-- All source degrees commute with all target degrees as coefficient actions. -/
theorem target_source_commute (r : GradedEnd Y) (s : (GradedEnd X)ᵐᵒᵖ) (x : Total X Y) :
    targetAction X Y r (sourceAction X Y s x) = sourceAction X Y s (targetAction X Y r x) :=
  totalComp_assoc s.unop x r

/-- The concrete source and target modules form a bimodule. -/
def coefficientSMulCommClass :
    letI := targetModule X Y
    letI := sourceModule X Y
    SMulCommClass (GradedEnd Y) (GradedEnd X)ᵐᵒᵖ (Total X Y) where
  smul_comm := target_source_commute X Y

@[simp]
theorem targetAction_include {a b : ℕ} (r : Ext.{w} Y Y b) (x : Ext.{w} X Y a) :
    targetAction X Y («include» r) («include» x) = «include» (x.comp r rfl) :=
  totalComp_include x r

@[simp]
theorem sourceAction_include {a b : ℕ} (r : Ext.{w} X X a) (x : Ext.{w} X Y b) :
    sourceAction X Y (MulOpposite.op («include» r)) («include» x) = «include» (r.comp x rfl) :=
  totalComp_include r x

/-- Grade-zero target action is the existing native Ext action by object endomorphisms. -/
theorem targetAction_ofEnd_include (r : End Y) {a : ℕ} (x : Ext.{w} X Y a) :
    targetAction X Y (totalOfEnd Y r) («include» x) = «include» (r • x) := by
  rw [targetAction_include]
  exact congrArg (DirectSum.of (Ext.{w} X Y) a) (smul_end_def r x).symm

variable {X Y} {Z : C}

theorem targetAction_totalComp (r : GradedEnd Z) (x : Total X Y) (y : Total Y Z) :
    targetAction X Z r (totalComp x y) = totalComp x (targetAction Y Z r y) :=
  totalComp_assoc x y r

theorem sourceAction_totalComp (r : (GradedEnd X)ᵐᵒᵖ) (x : Total X Y) (y : Total Y Z) :
    sourceAction X Z r (totalComp x y) = totalComp (sourceAction X Y r x) y :=
  (totalComp_assoc r.unop x y).symm

/-- The native total product is balanced over every degree of the middle self-Ext ring. -/
theorem totalComp_balanced (x : Total X Y) (r : GradedEnd Y) (y : Total Y Z) :
    totalComp (targetAction X Y r x) y = totalComp x (sourceAction Y Z (MulOpposite.op r) y) :=
  totalComp_assoc x r y

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem targetAction_smul (r : GradedEnd Y) (s : R) (x : Total X Y) :
    targetAction X Y r (s • x) = s • targetAction X Y r x := smul_totalComp s x r

theorem sourceAction_smul (r : (GradedEnd X)ᵐᵒᵖ) (s : R) (x : Total X Y) :
    sourceAction X Y r (s • x) = s • sourceAction X Y r x := totalComp_smul r.unop s x

end Scalar
end CategoryTheory.Abelian.Ext
