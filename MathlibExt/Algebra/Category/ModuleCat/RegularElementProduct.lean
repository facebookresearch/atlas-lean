/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: @toskua, Codex -/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
public import MathlibExt.Algebra.Homology.ShortComplex.CokernelComp
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Ordered products in principal right quotients

For a ring R, composition of the right-linear left-multiplication maps
L_b followed by L_a is L_(ab). The cyclic right quotients therefore form
the sequence R/bR → R/(ab)R → R/aR. Its first arrow sends [x] to [a*x],
and the second is the quotient projection.

If a is left-regular, this sequence is short exact; b may be arbitrary.
The kernel corresponds to aR/(ab)R, since (ab)R is contained in aR.
For two left-regular elements a,b, the canonical presentations of R/bR
and R/(ab)R are connected by the map with first component the identity
and second component L_a. No commutativity or coefficient flatness is used.

The regular right module is represented by ULift(Rᵐᵒᵖ), with carrier
height max(u,v). Ring and carrier universes are independent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- The class of a ring element in the cyclic right quotient R/aR. -/
def quotientClass (a r : R) : quotient.{u, v} R a :=
  (cokernel.π (leftMultiplication.{u, v} R a)).hom (ULift.up (MulOpposite.op r))

/-- The cyclic quotient class vanishes exactly when the element belongs
to the principal right ideal aR. -/
theorem quotientClass_eq_zero_iff (a r : R) :
    quotientClass.{u, v} R a r = 0 ↔ ∃ x : R, a * x = r := by
  let e := quotientIsoRange.{u, v} R a
  let x : rightRegular.{u, v} R := ULift.up (MulOpposite.op r)
  have hx : e.hom.hom (quotientClass.{u, v} R a r) =
      (Submodule.Quotient.mk x : rightRegular.{u, v} R ⧸ principalRightIdeal.{u, v} R a) :=
    ConcreteCategory.congr_hom
      (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (leftMultiplication.{u, v} R a)) x
  constructor
  · intro h
    have hz := congrArg e.hom.hom h
    rw [hx, map_zero] at hz
    exact (mem_principalRightIdeal_iff.{u, v} R a x).1
      ((Submodule.Quotient.mk_eq_zero (principalRightIdeal.{u, v} R a)).1 hz)
  · intro h
    apply (ModuleCat.mono_iff_injective e.hom).1 inferInstance
    rw [hx, map_zero]
    exact (Submodule.Quotient.mk_eq_zero (principalRightIdeal.{u, v} R a)).2
      ((mem_principalRightIdeal_iff.{u, v} R a x).2 h)

/-- Multiples a*r have zero class in R/aR. -/
@[simp]
theorem quotientClass_mul (a r : R) : quotientClass.{u, v} R a (a * r) = 0 :=
  (quotientClass_eq_zero_iff.{u, v} R a (a * r)).2 ⟨r, rfl⟩

/-- Left multiplication by b followed by left multiplication by a is
left multiplication by a*b, with this order for a noncommutative ring. -/
theorem leftMultiplication_comp (a b : R) :
    leftMultiplication.{u, v} R b ≫ leftMultiplication.{u, v} R a =
      leftMultiplication.{u, v} R (a * b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change (x.down * MulOpposite.op b) * MulOpposite.op a =
    x.down * (MulOpposite.op b * MulOpposite.op a)
  exact mul_assoc x.down (MulOpposite.op b) (MulOpposite.op a)

/-- The product right ideal (a*b)R is contained in aR. Thus aR/(a*b)R
is the relevant subquotient, with no reverse containment assumed. -/
theorem principalRightIdeal_mul_le (a b : R) :
    principalRightIdeal.{u, v} R (a * b) ≤ principalRightIdeal.{u, v} R a := by
  intro x hx
  obtain ⟨r, hr⟩ := (mem_principalRightIdeal_iff.{u, v} R (a * b) x).1 hx
  exact (mem_principalRightIdeal_iff.{u, v} R a x).2
    ⟨b * r, (mul_assoc a b r).symm.trans hr⟩

/-- Multiplication by a induces the right-module map R/bR → R/(a*b)R. -/
def quotientProductInclusion (a b : R) :
    quotient.{u, v} R b ⟶ quotient.{u, v} R (a * b) :=
  (ShortComplex.cokernelCompSequence
    (leftMultiplication.{u, v} R b) (leftMultiplication.{u, v} R a)).f ≫
      (cokernelIsoOfEq (leftMultiplication_comp.{u, v} R a b)).hom

/-- The identity on representatives induces the projection
R/(a*b)R → R/aR. -/
def quotientProductProjection (a b : R) :
    quotient.{u, v} R (a * b) ⟶ quotient.{u, v} R a :=
  (cokernelIsoOfEq (leftMultiplication_comp.{u, v} R a b)).inv ≫
    (ShortComplex.cokernelCompSequence
      (leftMultiplication.{u, v} R b) (leftMultiplication.{u, v} R a)).g

/-- The first quotient arrow is induced by multiplication by a. -/
@[reassoc]
theorem quotientProductInclusion_π (a b : R) :
    cokernel.π (leftMultiplication.{u, v} R b) ≫ quotientProductInclusion.{u, v} R a b =
      leftMultiplication.{u, v} R a ≫ cokernel.π (leftMultiplication.{u, v} R (a * b)) := by
  change cokernel.π (leftMultiplication.{u, v} R b) ≫
      (cokernel.map (leftMultiplication.{u, v} R b)
        (leftMultiplication.{u, v} R b ≫ leftMultiplication.{u, v} R a)
        (𝟙 _) (leftMultiplication.{u, v} R a) (by simp) ≫
          (cokernelIsoOfEq (leftMultiplication_comp.{u, v} R a b)).hom) = _
  rw [← Category.assoc, cokernel.π_desc, Category.assoc, π_comp_cokernelIsoOfEq_hom]

/-- The final quotient arrow is induced by the identity on the regular module. -/
@[reassoc]
theorem quotientProductProjection_π (a b : R) :
    cokernel.π (leftMultiplication.{u, v} R (a * b)) ≫
        quotientProductProjection.{u, v} R a b =
      cokernel.π (leftMultiplication.{u, v} R a) := by
  change cokernel.π (leftMultiplication.{u, v} R (a * b)) ≫
      ((cokernelIsoOfEq (leftMultiplication_comp.{u, v} R a b)).inv ≫
        cokernel.map (leftMultiplication.{u, v} R b ≫ leftMultiplication.{u, v} R a)
          (leftMultiplication.{u, v} R a) (leftMultiplication.{u, v} R b) (𝟙 _) (by simp)) = _
  rw [← Category.assoc, π_comp_cokernelIsoOfEq_inv, cokernel.π_desc, Category.id_comp]

/-- The first arrow sends a representative r modulo bR to a*r modulo (a*b)R. -/
@[simp]
theorem quotientProductInclusion_class (a b r : R) :
    (quotientProductInclusion.{u, v} R a b).hom (quotientClass.{u, v} R b r) =
      quotientClass.{u, v} R (a * b) (a * r) := by
  have h := ConcreteCategory.congr_hom (quotientProductInclusion_π.{u, v} R a b)
    (ULift.up (MulOpposite.op r))
  have hm : (leftMultiplication.{u, v} R a).hom (ULift.up (MulOpposite.op r)) =
      ULift.up (MulOpposite.op (a * r)) := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    rfl
  change (quotientProductInclusion.{u, v} R a b).hom (quotientClass.{u, v} R b r) =
    (cokernel.π (leftMultiplication.{u, v} R (a * b))).hom
      ((leftMultiplication.{u, v} R a).hom (ULift.up (MulOpposite.op r))) at h
  rw [hm] at h
  exact h

/-- The final arrow sends the class of r modulo (a*b)R to its class modulo aR. -/
@[simp]
theorem quotientProductProjection_class (a b r : R) :
    (quotientProductProjection.{u, v} R a b).hom (quotientClass.{u, v} R (a * b) r) =
      quotientClass.{u, v} R a r :=
  ConcreteCategory.congr_hom (quotientProductProjection_π.{u, v} R a b)
    (ULift.up (MulOpposite.op r))

/-- The ordered right-quotient maps form a short complex. -/
def quotientProductSequence (a b : R) : ShortComplex (ModuleCat.{max u v} Rᵐᵒᵖ) :=
  ShortComplex.mk (quotientProductInclusion.{u, v} R a b)
    (quotientProductProjection.{u, v} R a b) (by
      simp only [quotientProductInclusion, quotientProductProjection, Category.assoc,
        Iso.hom_inv_id_assoc]
      exact (ShortComplex.cokernelCompSequence
        (leftMultiplication.{u, v} R b) (leftMultiplication.{u, v} R a)).zero)

private def quotientProductSequenceIso (a b : R) :
    ShortComplex.cokernelCompSequence
      (leftMultiplication.{u, v} R b) (leftMultiplication.{u, v} R a) ≅
        quotientProductSequence.{u, v} R a b :=
  ShortComplex.isoMk (Iso.refl _)
    (cokernelIsoOfEq (leftMultiplication_comp.{u, v} R a b)) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp, quotientProductSequence,
      quotientProductInclusion])
    (by simp only [Iso.refl_hom, Category.comp_id, quotientProductSequence,
      quotientProductProjection, Iso.hom_inv_id_assoc])

/-- If a is left-regular, then 0 → R/bR → R/(a*b)R → R/aR → 0
is short exact. No regularity assumption on b is needed. -/
theorem quotientProductSequence_shortExact (a b : R) (ha : IsLeftRegular a) :
    (quotientProductSequence.{u, v} R a b).ShortExact := by
  letI : Mono (leftMultiplication.{u, v} R a) :=
    (leftMultiplication_mono_iff.{u, v} R a).2 ha
  exact ShortComplex.shortExact_of_iso (quotientProductSequenceIso.{u, v} R a b)
    (ShortComplex.cokernelCompSequence_shortExact
      (leftMultiplication.{u, v} R b) (leftMultiplication.{u, v} R a))

/-- The first quotient is the kernel of the projection to R/aR. Its
class map r ↦ a*r realizes the subquotient aR/(a*b)R. -/
def quotientProductKernelIso (a b : R) (ha : IsLeftRegular a) :
    quotient.{u, v} R b ≅ kernel (quotientProductProjection.{u, v} R a b) :=
  (quotientProductSequence_shortExact.{u, v} R a b ha).fIsKernel.conePointUniqueUpToIso
    (limit.isLimit (parallelPair (quotientProductProjection.{u, v} R a b) 0))

/-- The kernel comparison retains the actual quotient inclusion. -/
@[reassoc]
theorem quotientProductKernelIso_hom_ι (a b : R) (ha : IsLeftRegular a) :
    (quotientProductKernelIso.{u, v} R a b ha).hom ≫
        kernel.ι (quotientProductProjection.{u, v} R a b) =
      quotientProductInclusion.{u, v} R a b :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (quotientProductSequence_shortExact.{u, v} R a b ha).fIsKernel
    (limit.isLimit (parallelPair (quotientProductProjection.{u, v} R a b) 0))
    WalkingParallelPair.zero

/-- The canonical presentations are related by the identity on the first
regular module and multiplication by a on the second regular module. -/
def quotientProductPresentationMap (a b : R) :
    sequence.{u, v} R b ⟶ sequence.{u, v} R (a * b) where
  τ₁ := 𝟙 _
  τ₂ := leftMultiplication.{u, v} R a
  τ₃ := quotientProductInclusion.{u, v} R a b
  comm₁₂ := by
    change (𝟙 _) ≫ leftMultiplication.{u, v} R (a * b) =
      leftMultiplication.{u, v} R b ≫ leftMultiplication.{u, v} R a
    rw [Category.id_comp, leftMultiplication_comp]
  comm₂₃ := (quotientProductInclusion_π.{u, v} R a b).symm

/-- For two left-regular elements, the ordered presentation comparison is
a morphism in the category of short exact sequences. -/
def quotientProductPresentationMapOfRegular (a b : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) :
    (⟨sequence.{u, v} R b, sequence_shortExact.{u, v} R b hb⟩ :
      ShortComplex.ShortExactSequences (ModuleCat.{max u v} Rᵐᵒᵖ)) ⟶
    ⟨sequence.{u, v} R (a * b), sequence_shortExact.{u, v} R (a * b) (ha.mul hb)⟩ where
  hom := quotientProductPresentationMap.{u, v} R a b

end ModuleCat.RegularElement
