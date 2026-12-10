/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.GradedEnd
public import Mathlib.Algebra.Module.Hom

/-!
# Graded source and target coefficient actions

The target endomorphism ring acts by postcomposition. The opposite of
the source endomorphism ring acts by precomposition. These actions
commute and composition is balanced over the middle endomorphism ring.
Both actions are genuine ring homomorphisms to additive endomorphisms;
restriction of scalars supplies their ordinary module structures.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u r

namespace CochainComplex.HomComplex.CohomologyClass

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι]
  {C : Type u} [Category.{v} C] [Preadditive C]
  (degree : ι →+ ℤ) (K L : CochainComplex C ℤ)

/-- The target's graded endomorphism ring acts by actual total postcomposition. -/
def targetAction : GradedEnd degree L →+* AddMonoid.End (Total degree K L) where
  toFun r := (totalCompHom degree).flip r
  map_zero' := by ext x; exact totalComp_zero degree x
  map_one' := by ext x; rw [gradedEnd_one]; exact totalComp_id degree x
  map_add' r s := by ext x; exact totalComp_add degree x r s
  map_mul' r s := by
    ext x
    change totalComp degree x (r * s) = totalComp degree (totalComp degree x s) r
    rw [gradedEnd_mul]
    exact (totalComp_assoc degree x s r).symm

/-- The opposite of the source's graded endomorphism ring acts by actual precomposition. -/
def sourceAction : (GradedEnd degree K)ᵐᵒᵖ →+* AddMonoid.End (Total degree K L) where
  toFun r := totalCompHom degree r.unop
  map_zero' := by ext x; exact zero_totalComp degree x
  map_one' := by ext x; rw [gradedEnd_one]; exact id_totalComp degree x
  map_add' r s := by ext x; exact add_totalComp degree r.unop s.unop x
  map_mul' r s := by
    ext x
    change totalComp degree (s.unop * r.unop) x =
      totalComp degree r.unop (totalComp degree s.unop x)
    rw [gradedEnd_mul]
    exact totalComp_assoc degree r.unop s.unop x

@[simp]
theorem targetAction_apply (r : GradedEnd degree L) (x : Total degree K L) :
    targetAction degree K L r x = totalComp degree x r := rfl

@[simp]
theorem sourceAction_apply (r : (GradedEnd degree K)ᵐᵒᵖ) (x : Total degree K L) :
    sourceAction degree K L r x = totalComp degree r.unop x := rfl

/-- Restriction along the target action supplies an ordinary module. -/
def targetModule : Module (GradedEnd degree L) (Total degree K L) :=
  Module.compHom (Total degree K L) (targetAction degree K L)

/-- Restriction along the source action supplies an ordinary right module. -/
def sourceModule : Module (GradedEnd degree K)ᵐᵒᵖ (Total degree K L) :=
  Module.compHom (Total degree K L) (sourceAction degree K L)

theorem targetModule_smul (r : GradedEnd degree L) (x : Total degree K L) :
    letI := targetModule degree K L
    r • x = totalComp degree x r := rfl

theorem sourceModule_smul (r : (GradedEnd degree K)ᵐᵒᵖ) (x : Total degree K L) :
    letI := sourceModule degree K L
    r • x = totalComp degree r.unop x := rfl

/-- Source and target actions commute on every finite sum, without a commutativity premise. -/
theorem target_source_commute (r : GradedEnd degree L) (s : (GradedEnd degree K)ᵐᵒᵖ)
    (x : Total degree K L) :
    targetAction degree K L r (sourceAction degree K L s x) =
      sourceAction degree K L s (targetAction degree K L r x) :=
  totalComp_assoc degree s.unop x r

/-- The two concrete module structures form a bimodule. -/
def coefficientSMulCommClass :
    letI := targetModule degree K L
    letI := sourceModule degree K L
    SMulCommClass (GradedEnd degree L) (GradedEnd degree K)ᵐᵒᵖ (Total degree K L) where
  smul_comm := target_source_commute degree K L

@[simp]
theorem targetAction_include {i j : ι} (r : Grade degree L L j) (x : Grade degree K L i) :
    targetAction degree K L («include» degree r) («include» degree x) =
      «include» degree (x.comp r (degree.map_add i j).symm) :=
  totalComp_include degree x r

@[simp]
theorem sourceAction_include {i j : ι} (r : Grade degree K K i) (x : Grade degree K L j) :
    sourceAction degree K L (MulOpposite.op («include» degree r)) («include» degree x) =
      «include» degree (r.comp x (degree.map_add i j).symm) :=
  totalComp_include degree r x

@[simp]
theorem targetAction_ofEnd (r : End L) (x : Total degree K L) :
    targetAction degree K L (totalOfEnd degree L r) x = totalPostcomp degree r.asHom x := rfl

@[simp]
theorem sourceAction_ofEnd (r : End K) (x : Total degree K L) :
    sourceAction degree K L (MulOpposite.op (totalOfEnd degree K r)) x =
      totalPrecomp degree r.asHom x := rfl

/-- With identical source and target, the target action is ordinary left ring multiplication. -/
theorem targetAction_self (r x : GradedEnd degree K) : targetAction degree K K r x = r * x :=
  (gradedEnd_mul degree K r x).symm

/-- With identical source and target, the source action is ordinary right ring multiplication. -/
theorem sourceAction_self (r : (GradedEnd degree K)ᵐᵒᵖ) (x : GradedEnd degree K) :
    sourceAction degree K K r x = x * r.unop := (gradedEnd_mul degree K x r.unop).symm

variable {K L} {M N : CochainComplex C ℤ}

/-- A target action on a product is the target action on its final factor. -/
theorem targetAction_totalComp (r : GradedEnd degree M) (x : Total degree K L)
    (y : Total degree L M) :
    targetAction degree K M r (totalComp degree x y) =
      totalComp degree x (targetAction degree L M r y) := totalComp_assoc degree x y r

/-- A source action on a product is the source action on its first factor. -/
theorem sourceAction_totalComp (r : (GradedEnd degree K)ᵐᵒᵖ) (x : Total degree K L)
    (y : Total degree L M) :
    sourceAction degree K M r (totalComp degree x y) =
      totalComp degree (sourceAction degree K L r x) y :=
  (totalComp_assoc degree r.unop x y).symm

/-- Composition is balanced over the full middle graded endomorphism ring. -/
theorem totalComp_balanced (x : Total degree K L) (r : GradedEnd degree L)
    (y : Total degree L M) :
    totalComp degree (targetAction degree K L r x) y =
      totalComp degree x (sourceAction degree L M (MulOpposite.op r) y) :=
  totalComp_assoc degree x r y

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

/-- The graded target action commutes with the original scalar action. -/
theorem targetAction_smul (r : GradedEnd degree L) (s : R) (x : Total degree K L) :
    targetAction degree K L r (s • x) = s • targetAction degree K L r x :=
  smul_totalComp degree s x r

/-- The graded source action commutes with the original scalar action. -/
theorem sourceAction_smul (r : (GradedEnd degree K)ᵐᵒᵖ) (s : R) (x : Total degree K L) :
    sourceAction degree K L r (s • x) = s • sourceAction degree K L r x :=
  totalComp_smul degree r.unop s x

end Scalar
end CochainComplex.HomComplex.CohomologyClass
