/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyKernelChart

/-!
# Actual identity/exact joint graph quotient

One identity exact homology comparison and one arbitrary actual exact
comparison give the native graph map. The original target difference reader is
surjective and has exactly that graph as kernel. Native quotient-by-kernel
equivalence gives its actual cokernel quotient, with no target result or
categorical pullback factory assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual identity/exact joint comparison is its original homology graph.**
For original `G,S,r,m,h`, the native joint map sends `h` to `(h,G_H(h))`.
Its first coordinate is earned from the original identity exact homology law.

Source: the actual native joint product and raw identity exact homology comparison.
-/
theorem jointExactHomology_identity_apply
    (h : (coefficientHomologyFunctor r m).obj S) :
    jointExactHomologyLinearMap (𝟭 C) G r S m h =
      (h, exactCoefficientHomologyLinearMap G r S m h) := by
  apply Prod.ext
  · exact exactCoefficientHomologyLinearMap_id r S m h
  · rfl

/-- **The actual identity/exact joint graph has its original target-difference reader.**
For original `G,S,r,m`, the linear map `(h,k)↦k-G_H(h)` is built from the actual
second exact homology comparison, with independent original module carriers.

Source: actual raw exact homology linearity and original native product module operations.
-/
def jointExactHomologyGraphDifference :
    ((coefficientHomologyFunctor r m).obj S ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) →ₗ[A]
    (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) where
  toFun p := p.2 - exactCoefficientHomologyLinearMap G r S m p.1
  map_add' p q := by
    change p.2 + q.2 - exactCoefficientHomologyLinearMap G r S m (p.1 + q.1) =
      (p.2 - exactCoefficientHomologyLinearMap G r S m p.1) +
        (q.2 - exactCoefficientHomologyLinearMap G r S m q.1)
    rw [map_add]
    exact (sub_add_sub_comm _ _ _ _).symm
  map_smul' a p := by
    change a • p.2 - exactCoefficientHomologyLinearMap G r S m (a • p.1) =
      a • (p.2 - exactCoefficientHomologyLinearMap G r S m p.1)
    rw [map_smul, smul_sub]

/-- **The actual target-difference reader is surjective by original second-coordinate vectors.**
For original `G,S,r,m,k`, `(0,k)` maps to `k`, with the native exact comparison
preserving the original zero source vector.

Source: original actual difference reader and native exact homology-map zero preservation.
-/
theorem jointExactHomologyGraphDifference_surjective :
    Function.Surjective (jointExactHomologyGraphDifference G r S m) := by
  intro k
  refine ⟨(0, k), ?_⟩
  change k - exactCoefficientHomologyLinearMap G r S m 0 = k
  rw [map_zero, sub_zero]

/-- **The actual difference-reader kernel is exactly the original identity/exact graph image.**
For original `G,S,r,m`, `k-G_H(h)=0` iff the original pair `(h,k)` is in the actual
joint comparison range. The witness is the same original first coordinate `h`.

Source: native difference-zero identity and earned actual identity exact homology coordinate.
-/
theorem jointExactHomologyGraphDifference_kernel :
    (jointExactHomologyGraphDifference G r S m).ker =
      (jointExactHomologyLinearMap (𝟭 C) G r S m).range := by
  apply Submodule.ext
  intro p
  constructor
  · intro hp
    have he : p.2 = exactCoefficientHomologyLinearMap G r S m p.1 := sub_eq_zero.mp hp
    refine ⟨p.1, ?_⟩
    rw [jointExactHomology_identity_apply]
    exact Prod.ext rfl he.symm
  · rintro ⟨h, rfl⟩
    change jointExactHomologyGraphDifference G r S m
      (jointExactHomologyLinearMap (𝟭 C) G r S m h) = 0
    rw [jointExactHomology_identity_apply]
    change exactCoefficientHomologyLinearMap G r S m h -
      exactCoefficientHomologyLinearMap G r S m h = 0
    exact sub_self _

/-- **The actual original joint graph quotient is the native second target homology module.**
For original `G,S,r,m`, the quotient of the actual target homology product by
`range(id,G_H)` is linearly equivalent to the original exact target homology module,
through the actual difference reader and its proved graph kernel.

Source: native equal-submodule quotient and actual surjective linear kernel equivalence.
-/
def jointExactHomologyGraphQuotientEquiv :
    (((coefficientHomologyFunctor r m).obj S ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
      (jointExactHomologyLinearMap (𝟭 C) G r S m).range) ≃ₗ[A]
    (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) :=
  (Submodule.quotEquivOfEq _ _ (jointExactHomologyGraphDifference_kernel G r S m).symm).trans
    ((jointExactHomologyGraphDifference G r S m).quotKerEquivOfSurjective
      (jointExactHomologyGraphDifference_surjective G r S m))

/-- **The actual graph-quotient chart keeps the original target difference of a pair.**
For original `G,S,r,m,(h,k)`, its quotient class is sent to the actual `k-G_H(h)`.

Source: native quotient equivalence representatives of the original difference reader.
-/
theorem jointExactHomologyGraphQuotientEquiv_mk
    (p : (coefficientHomologyFunctor r m).obj S ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyGraphQuotientEquiv G r S m (Submodule.Quotient.mk p) =
      p.2 - exactCoefficientHomologyLinearMap G r S m p.1 := by
  simp only [jointExactHomologyGraphQuotientEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **The actual identity/exact joint comparison always detects original homology vectors.**
For original `G,S,r,m`, the actual graph map is injective by its original identity
coordinate, without any faithfulness or injectivity assumption on `G_H`.

Source: earned native identity exact homology coordinate and first projection.
-/
theorem jointExactHomology_identity_injective :
    Function.Injective (jointExactHomologyLinearMap (𝟭 C) G r S m) := by
  intro h h' he
  have hh := congrArg Prod.fst he
  rwa [jointExactHomology_identity_apply, jointExactHomology_identity_apply] at hh

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
