/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.Projective
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# Projective PBW on an idempotent ideal of `ZMod 6`

For `R = ZMod 6`, multiplication by `3` is an idempotent `R`-linear map.
Its image `M` is a direct summand of `R`, hence projective. The element `3`
is nonzero in `M`, while `2` annihilates every element of `M`. Since `2`
is nonzero in `R`, faithfulness of a nonzero free module rules out freeness.

Give `M` the zero Lie bracket. Projective PBW and injectivity of the native
UEA generator map then apply to this projective nonfree Lie module. The
inclusion `M → R` independently induces a native UEA algebra map taking
the generator represented by `3` to `3`, so that generator is nonzero.
-/

noncomputable section

namespace IdempotentProjectivePBWTest

private abbrev R := ZMod 6

private theorem three_mul_three : (3 : R) * 3 = 3 := by decide

private theorem two_mul_three : (2 : R) * 3 = 0 := by decide

private theorem three_nonzero : (3 : R) ≠ 0 := by decide

private theorem two_nonzero : (2 : R) ≠ 0 := by decide

/-- Multiplication by the idempotent `3` in `ZMod 6`. -/
private def idempotentProjection : R →ₗ[R] R where
  toFun x := 3 * x
  map_add' x y := mul_add 3 x y
  map_smul' r x := by
    change (3 : R) * (r * x) = r * ((3 : R) * x)
    rw [← mul_assoc, mul_comm (3 : R) r, mul_assoc]

private theorem idempotentProjection_idempotent (x : R) :
    idempotentProjection (idempotentProjection x) = idempotentProjection x := by
  change (3 : R) * ((3 : R) * x) = (3 : R) * x
  rw [← mul_assoc, three_mul_three]

private abbrev M := ↥(LinearMap.range idempotentProjection)

private abbrev inclusion : M →ₗ[R] R :=
  (LinearMap.range idempotentProjection).subtype

private abbrev projection : R →ₗ[R] M := idempotentProjection.rangeRestrict

/-- The image inclusion and the idempotent projection form an explicit retraction. -/
private theorem projection_comp_inclusion : projection.comp inclusion = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change idempotentProjection (x : R) = (x : R)
  rcases x.property with ⟨y, hy⟩
  rw [← hy]
  exact idempotentProjection_idempotent y

/-- Projectivity follows from the retraction of the free rank-one scalar module. -/
private theorem image_projective : Module.Projective R M :=
  Module.Projective.of_split inclusion projection projection_comp_inclusion

local instance : Module.Projective R M := image_projective

private def three : M := projection 1

private theorem three_coe : (three : R) = 3 := by
  change (3 : R) * 1 = 3
  exact mul_one 3

private theorem three_ne_zero : three ≠ 0 := by
  intro h
  have hc := congrArg (fun x : M => (x : R)) h
  change (three : R) = 0 at hc
  rw [three_coe] at hc
  exact three_nonzero hc

local instance : Nontrivial M := ⟨⟨three, 0, three_ne_zero⟩⟩

/-- The nonzero scalar `2` annihilates the entire idempotent image. -/
private theorem two_smul (x : M) : (2 : R) • x = 0 := by
  apply Subtype.ext
  change (2 : R) * (x : R) = 0
  rcases x.property with ⟨y, hy⟩
  rw [← hy]
  change (2 : R) * ((3 : R) * y) = 0
  rw [← mul_assoc, two_mul_three, zero_mul]

/-- A nonzero free module is faithful, contradicting the scalar `2` annihilator. -/
private theorem image_not_free : ¬Module.Free R M := by
  intro h
  letI : Module.Free R M := h
  have htwo : (2 : R) = 0 :=
    FaithfulSMul.eq_of_smul_eq_smul (fun x : M => by rw [two_smul, zero_smul])
  exact two_nonzero htwo

local instance : LieRing M where
  __ := inferInstanceAs (AddCommGroup M)
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

local instance : LieAlgebra R M where
  __ := inferInstanceAs (Module R M)
  lie_smul r _ _ := by
    change (0 : M) = r • (0 : M)
    rw [smul_zero]

local instance : IsLieAbelian M where
  trivial _ _ := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The image inclusion is a Lie map to the commutator Lie algebra of `R`. -/
private def inclusionLie : M →ₗ⁅R⁆ R where
  __ := inclusion
  map_lie' := by
    intro x y
    change (0 : R) = (x : R) * (y : R) - (y : R) * (x : R)
    rw [mul_comm (x : R) (y : R), sub_self]

/-- A generator detector from the native UEA universal property, independent of PBW. -/
private def independentDetector : UniversalEnvelopingAlgebra R M →ₐ[R] R :=
  UniversalEnvelopingAlgebra.lift R inclusionLie

private theorem independentDetector_ι (x : M) :
    independentDetector (UniversalEnvelopingAlgebra.ι R x) = (x : R) :=
  UniversalEnvelopingAlgebra.lift_ι_apply R inclusionLie x

private theorem independentDetector_generator :
    independentDetector (UniversalEnvelopingAlgebra.ι R three) = (3 : R) :=
  (independentDetector_ι three).trans three_coe

private theorem generator_nonzero_by_detector :
    UniversalEnvelopingAlgebra.ι R three ≠ 0 := by
  intro h
  have hdet := congrArg independentDetector h
  rw [independentDetector_generator, map_zero] at hdet
  exact three_nonzero hdet

/-- The projective endpoint applies to the original idempotent image with zero bracket. -/
private def imagePBW : SymmetricAlgebra R M ≃ₐ[R]
    UniversalEnvelopingAlgebra.AssociatedGraded R M :=
  UniversalEnvelopingAlgebra.symmetricPBWEquivOfProjective R M

private theorem imagePBW_isCanonical :
    imagePBW.toAlgHom = UniversalEnvelopingAlgebra.symmetricComparison R M := rfl

private theorem imagePBW_generator :
    imagePBW (SymmetricAlgebra.ι R M three) =
      UniversalEnvelopingAlgebra.associatedGradedGeneratorSymbol R M three :=
  UniversalEnvelopingAlgebra.symmetricPBWEquivOfProjective_ι R M three

private theorem imageUEA_injective :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := M)) :=
  UniversalEnvelopingAlgebra.ι_injective_of_projective R M

private theorem generator_nonzero_by_projective_endpoint :
    UniversalEnvelopingAlgebra.ι R three ≠ 0 := by
  intro h
  have hzero : UniversalEnvelopingAlgebra.ι R three =
      UniversalEnvelopingAlgebra.ι R (0 : M) := by
    simpa only [map_zero] using h
  exact three_ne_zero (imageUEA_injective hzero)

end IdempotentProjectivePBWTest
