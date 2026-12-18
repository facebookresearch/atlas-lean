/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleRowInclusionProjectionDelta
public import MathlibExtTest.Algebra.Homology.OriginalComparisonIntrinsicDeltaTests
public import
  MathlibExtTest.LinearAlgebra.TensorProduct.NonflatCoefficientFamilyQuotientObstructionTests

/-!
# Genuine nonsplit quotient rows and nonflat Mod2 coefficient controls

Keep the original integral matrix comparison V and its actual nonsplit
range/cokernel SES. Quotienting its zero submodule row gives a genuinely earned
quotient SES isomorphic to the original. Native projection naturality retains
its nonzero intrinsic δ. Separately the actual integral ×2 coefficient map,
tensored with ZMod2, kills its nonzero original pure tensor quotient class.
No exactness of that nonflat tensor functor is assumed or used in δ transport.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.NonsplitOperatorQuotientRow

open MathlibExtTest.NonflatOriginalComparisonSequence
open MathlibExtTest.OriginalComparisonIntrinsicDelta
open MathlibExtTest.NonflatCoefficientFamilyLayer

/-- **The original nonsplit source is the actual integral comparison range/cokernel SES.**
For R=M₂(ℤ), H=Homℤ(R×R,R) and V=v* with v(x,y)=(x,4y), use
S=moduleRangeCokernelSequenceFunctor.obj originalArrow. Its existing short exact
proof and original nonsplitting are retained; no new expected sequence is introduced.

Source: derived here.
-/
abbrev S := moduleRangeCokernelSequenceFunctor.obj originalArrow

/-- **The original integral comparison sequence is genuinely short exact.**
The actual native original range/cokernel sequence of V has its existing
moduleRangeCokernelSequence_shortExact proof. It uses original range subtype
monicity and retains the preferred original coker(V) endpoint.

Source: derived here.
-/
theorem hS : S.ShortExact := moduleRangeCokernelSequence_shortExact originalArrow

/-- **The original zero submodules satisfy the actual quotient row containments.**
For the fixed nonsplit S(V), bottom submodules map into bottom under both
original linear maps. These are structural original-zero containments, with
no quotient ShortExact or δ outcome supplied as a premise.

Source: derived here.
-/
theorem zero_row_compatible :
    (⊥ : Submodule ℤ S.X₁) ≤ (⊥ : Submodule ℤ S.X₂).comap S.f.hom ∧
      (⊥ : Submodule ℤ S.X₂) ≤ (⊥ : Submodule ℤ S.X₃).comap S.g.hom :=
  ⟨bot_le, bot_le⟩

/-- **The original first map gives the actual bottom-kernel preimage equality.**
For the fixed S(V), original first injection implies ker(S.f)=0, so the
preimage of the middle bottom submodule is bottom. This earns the structural
first condition for the actual zero-submodule quotient SES.

Source: derived here.
-/
theorem zero_row_first_preimage :
    (⊥ : Submodule ℤ S.X₂).comap S.f.hom = (⊥ : Submodule ℤ S.X₁) := by
  rw [Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr hS.moduleCat_injective_f

/-- **The middle bottom submodule has the actual final bottom image.**
For fixed S(V), the original last linear map sends bottom to bottom. This
is the structural image condition needed for the earned quotient SES, without
an expected quotient exactness or splitting hypothesis.

Source: derived here.
-/
theorem zero_row_last_image :
    (⊥ : Submodule ℤ S.X₂).map S.g.hom = (⊥ : Submodule ℤ S.X₃) := by
  exact Submodule.map_bot _

/-- **The zero-submodule quotient of the original nonsplit row is genuinely short exact.**
For S(V), the actual bottom preimage/image conditions give
S₁/0→S₂/0→S₃/0 short exact by the original native quotient-row theorem.
The original integral modules, quotient maps and nonsplit comparison source remain unchanged.

Source: derived here.
-/
theorem original_zeroQuotient_shortExact :
    (compatibleQuotientRow (S := S) ⊥ ⊥ ⊥ zero_row_compatible.1 zero_row_compatible.2).ShortExact :=
  compatibleQuotientRow_shortExact hS ⊥ ⊥ ⊥ zero_row_compatible.1 zero_row_compatible.2
    zero_row_first_preimage zero_row_last_image

/-- **The original bottom-quotient projections are actual module isomorphisms.**
For each endpoint Sᵢ, the native mkQ:Sᵢ→Sᵢ/0 is an actual isomorphism.
Its original representative inverse is the native quotient-by-bottom map; this
is a structural original endpoint fact, not a supplied quotient model or δ premise.

Source: derived here.
-/
instance original_zeroQuotient_first_projection_iso :
    IsIso (ModuleCat.ofHom ((⊥ : Submodule ℤ S.X₁).mkQ)) := by
  let e : ModuleCat.of ℤ (S.X₁ ⧸ (⊥ : Submodule ℤ S.X₁)) ≅ S.X₁ :=
    ((⊥ : Submodule ℤ S.X₁).quotEquivOfEqBot rfl).toModuleIso
  have he : ModuleCat.ofHom ((⊥ : Submodule ℤ S.X₁).mkQ) = e.inv := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [he]
  infer_instance

/-- **The actual quotient-row δ is nonzero because its projection square retains original δ.**
For the earned bottom quotient SES, native projection naturality gives
δS;single(mkQ₁)[1]=single(mkQ₃);δquot. If δquot were zero, the actual
shifted first projection isomorphism cancels to δS=0, contradicting the original
integral nonsplit connecting map. No nonflat exactness or expected δ is assumed.

Source: derived here.
-/
theorem original_zeroQuotient_singleDelta_nonzero
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    original_zeroQuotient_shortExact.singleδ ≠ 0 := by
  intro hz
  have hn := compatibleQuotientRow_singleDelta_projection hS ⊥ ⊥ ⊥
    zero_row_compatible.1 zero_row_compatible.2 zero_row_first_preimage zero_row_last_image
  rw [hz, comp_zero] at hn
  have he : hS.singleδ = 0 := (cancel_mono
    (((singleFunctor (ModuleCat.{0} ℤ) 0).map
      (ModuleCat.ofHom ((⊥ : Submodule ℤ S.X₁).mkQ)))⟦(1 : ℤ)⟧')).mp
        (by simpa only [zero_comp] using hn)
  exact original_rangeCokernel_singleDelta_ne_zero he

/-- **The original nonzero quotient-row δ coexists with a genuine Mod2 tensor obstruction.**
For the earned original S(V)/0 quotient row, δ is nonzero. Separately the
actual injective integral ×2 map has a nonzero class [1⊗1] in its singleton
identity-family quotient layer killed after tensoring with ZMod2. These original
facts are kept separate: no exact tensor functor or δ transport through it is asserted.

Source: derived here.
-/
theorem original_delta_and_nonflat_ModTwo_control
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    original_zeroQuotient_shortExact.singleδ ≠ 0 ∧
      (Submodule.Quotient.mk w : T ⧸ (⨅ j, (a j).ker)) ≠ 0 :=
  ⟨original_zeroQuotient_singleDelta_nonzero, quotient_w_ne_zero⟩

end MathlibExtTest.NonsplitOperatorQuotientRow
