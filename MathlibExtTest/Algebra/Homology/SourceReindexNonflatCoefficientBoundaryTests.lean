/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceTransformationCoherence
public import MathlibExt.Algebra.Homology.ShortComplex.NativeSingleDeltaSplitEndpointReflection
public import MathlibExtTest.Algebra.Homology.NonsplitSequenceCoefficientModTwoTests
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual nonflat coefficient failure and source-reindexed nonsplit boundaries

Source pullback along arbitrary functors retains the actual nonsplit integral
comparison sequence and its nonzero native boundary. A different operation,
coefficient extension ℤ→ZMod2, sends the injective ×2 map to a map killing
the original nonzero tensor 1⊗1. This prevents using source-coordinate naturality
to assert arbitrary target kernel or mono preservation. The original positive
boundary and actual nonflat obstruction remain separate, with unchanged maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped TensorProduct

namespace MathlibExtTest.SourceReindexNonflatCoefficientBoundary

open MathlibExtTest.NonsplitSequenceCoefficientModTwo

/-- **The actual coefficient extension is the native integral-to-Mod2 scalar functor.**
Let χ:ℤ→ZMod2 be the canonical ring map. Native ModuleCat.extendScalars χ
sends M to ZMod2⊗ℤM and f to id⊗f. No exactness, kernel preservation
or derived boundary outcome is included in this functor definition.

Source: derived here.
-/
abbrev χ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

/-- **The original integral coefficient endomorphism is multiplication by two.**
For M=ℤ, set u(x)=2x as the native ℤ-linear scalar multiple of identity.
This actual map is the one extended by χ; neither its source module nor
its coefficient order is replaced by a model with assumed injectivity.

Source: derived here.
-/
def u : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

/-- **The actual integral multiplication-by-two map is injective before coefficient extension.**
For x,y∈ℤ, u(x)=u(y) gives 2x=2y. Integral cancellation proves
original injectivity, with no flatness or target-kernel condition assumed.

Source: derived here.
-/
theorem u_injective : Function.Injective u := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

/-- **The actual nonflat coefficient witness lies in ZMod2⊗ℤℤ.**
For the original integral module, extension along χ gives T=ZMod2⊗ℤℤ.
The witness z=(1:ZMod2)⊗(1:ℤ) is in that same actual tensor carrier,
not in an assumed quotient or kernel comparison model.

Source: derived here.
-/
abbrev T := (ModuleCat.extendScalars χ).obj (ModuleCat.of ℤ ℤ)

/-- **The actual original pure tensor is one by one in the extended module.**
Set z=1⊗1∈T. The native tensor right unitor reads this original element
as 1∈ZMod2, retaining the coefficient extension's actual order ZMod2⊗ℤℤ.

Source: derived here.
-/
def z : T := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)

/-- **The actual extended-module pure tensor witness is nonzero.**
For z above, TensorProduct.rid ℤ (ZMod2) sends z to 1. Since
1≠0 in the actual finite coefficient ring, z≠0 in T; this proves the
obstruction in its native original carrier without a flatness assumption.

Source: derived here.
-/
theorem z_ne_zero : z ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.rid ℤ (ZMod 2)) hz
  have h1 : (1 : ZMod 2) = 0 := by
    simpa only [z, TensorProduct.rid_tmul, one_smul, map_zero] using h
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- **Native coefficient extension of the actual injective map kills z.**
For u(x)=2x and z=1⊗1, native extendScalars sends z to 1⊗2.
Tensor balance moves2 to the ZMod2 factor, where2•1=0. Thus the
same original nonzero witness lies in the actual extended map's kernel;
no preservation of original injectivity is asserted.

Source: derived here.
-/
theorem extend_u_z_zero :
    (ModuleCat.extendScalars χ).map (ModuleCat.ofHom u) z = 0 := by
  rw [z, ModuleCat.ExtendScalars.map_tmul]
  change (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) = 0
  have hbalance : (1 : ZMod 2) ⊗ₜ[ℤ] (2 : ℤ) =
      ((2 : ℤ) • (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using
      (TensorProduct.tmul_smul (2 : ℤ) (1 : ZMod 2) (1 : ℤ))
  rw [hbalance]
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h2, TensorProduct.zero_tmul]

/-- **The actual coefficient extension does not preserve this original monomorphism.**
For native u, source injectivity holds, but the extended map sends z and
0 to the same value with z≠0. Consequently that actual coefficient map
is not injective. This is a concrete obstruction to blanket target kernel
transport, distinct from source-category reindexing and native split-map preservation.

Source: derived here.
-/
theorem extend_u_not_injective :
    ¬ Function.Injective ((ModuleCat.extendScalars χ).map (ModuleCat.ofHom u)) := by
  intro hi
  exact z_ne_zero (hi (by rw [extend_u_z_zero, map_zero]))

universe uC vC uD vD

variable (C : Type uC) [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (F : D ⥤ C)

/-- **Arbitrary source pullback retains the actual nonsplit comparison boundary.**
For X∈D, the original constant comparison sequence over C pulled back
along F is still the same integral S(V)/0. Its genuinely earned short
exact value has nonzero native δ, by the actual original comparison witness.
No target coefficient extension or nonflat kernel preservation is involved.

Source: derived here.
-/
theorem reindexed_original_singleDelta_ne_zero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] (X : D) :
    ((originalNonsplitBottomSubmodules C).reindex_quotientRowFunctor_shortExact F
      (originalNonsplitSequenceFunctor_shortExact C)
      (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) X).singleδ ≠ 0 :=
  originalNonsplitQuotientFunctor_singleDelta_ne_zero C (F.obj X)

/-- **The actual reindexed nonsplit boundary and nonflat coefficient failure coexist.**
For any original source functor F and X∈D, the reindexed original
comparison δ is nonzero. The separate coefficient χ sends the original
injective u to a noninjective map. These original facts show why source
pullback coherence cannot supply arbitrary target exactness or kernel preservation.

Source: derived here.
-/
theorem reindexed_boundary_and_actual_nonflat_coefficient
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] (X : D) :
    ((originalNonsplitBottomSubmodules C).reindex_quotientRowFunctor_shortExact F
      (originalNonsplitSequenceFunctor_shortExact C)
      (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) X).singleδ ≠ 0 ∧
      ¬ Function.Injective ((ModuleCat.extendScalars χ).map (ModuleCat.ofHom u)) :=
  ⟨reindexed_original_singleDelta_ne_zero C F X, extend_u_not_injective⟩

end MathlibExtTest.SourceReindexNonflatCoefficientBoundary
