/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelChain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonsplit original integral filtration and its native boundary

The original module is `ℤ`, the smaller submodule is zero and the larger one
is the kernel of the native scalar map to `ZMod 2`. Its actual factor row is
short exact and nonsplit. The final class of one is nonzero and killed by two,
whereas the middle quotient has no nonzero element killed by two. Original
integer coefficient maps give zero/id controls on the native boundary.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.SubmoduleFactorIntegralBoundary

/-- **The original parity map is the native scalar map to the element one of `ZMod 2`.**
Its source and target are the original integral modules.

Source: derived here.
-/
abbrev parity : ℤ →ₗ[ℤ] ZMod 2 := LinearMap.toSpanSingleton ℤ (ZMod 2) (1 : ZMod 2)

/-- **The original smaller filtration submodule is zero.**
The middle quotient is kept as its native quotient object.

Source: derived here.
-/
abbrev P : Submodule ℤ ℤ := ⊥

/-- **The original larger submodule is the actual parity kernel.**
No quotient identification or predicted exactness property is stored in it.

Source: derived here.
-/
def Q : Submodule ℤ ℤ := LinearMap.ker parity

/-- **The original two submodules are nested.**
This is the only input needed by the general native factor-row constructor.

Source: derived here.
-/
theorem nested : P ≤ Q := bot_le

/-- **The integer two belongs to the actual larger submodule.**
Its native parity image is the scalar-two multiple of one in `ZMod 2`.

Source: derived here.
-/
theorem two_mem_Q : (2 : ℤ) ∈ Q := by
  change (2 : ℤ) • (1 : ZMod 2) = 0
  decide

/-- **The integer one is outside the actual larger submodule.**
The native parity map reads it as the nonzero element one of `ZMod 2`.

Source: derived here.
-/
theorem one_not_mem_Q : (1 : ℤ) ∉ Q := by
  intro h
  change (1 : ℤ) • (1 : ZMod 2) = 0 at h
  rw [one_smul] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) h

/-- **The original middle quotient detects zero of each integer representative.**
This uses the native quotient relation for the actual zero submodule.

Source: derived here.
-/
theorem middle_mkQ_zero_iff (n : ℤ) : P.mkQ n = 0 ↔ n = 0 := by
  change (Submodule.Quotient.mk n : ℤ ⧸ (⊥ : Submodule ℤ ℤ)) = 0 ↔ n = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- **The actual final quotient has its original class of one.**
The class is defined in `ℤ/Q`, without an isomorphism to a chosen model.

Source: derived here.
-/
def oneFinal : ℤ ⧸ Q := Q.mkQ 1

/-- **The actual middle quotient has its original class of one.**
The same integer supplies the middle coefficient controls.

Source: derived here.
-/
def oneMiddle : ℤ ⧸ P := P.mkQ 1

/-- **The final original class of one is nonzero.**
Native quotient zero membership is exactly the proved parity-kernel condition.

Source: derived here.
-/
theorem oneFinal_nonzero : oneFinal ≠ 0 :=
  fun h => one_not_mem_Q (Submodule.Quotient.mk_eq_zero.mp h)

/-- **The final original class of one is killed by integer two.**
Its original representative two belongs to the larger submodule.

Source: derived here.
-/
theorem oneFinal_two_zero : (2 : ℤ) • oneFinal = 0 := by
  change (2 : ℤ) • Q.mkQ 1 = 0
  rw [← Q.mkQ.map_smul]
  apply Submodule.Quotient.mk_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using two_mem_Q

/-- **The original middle quotient has no nonzero element killed by integer two.**
An actual integer representative and integral cancellation prove the claim.

Source: derived here.
-/
theorem middle_two_zero (x : ℤ ⧸ P) (hx : (2 : ℤ) • x = 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := P.mkQ_surjective x
  apply (middle_mkQ_zero_iff n).mpr
  have hn : P.mkQ ((2 : ℤ) • n) = 0 := (P.mkQ.map_smul (2 : ℤ) n).trans hx
  have hmul : (2 : ℤ) * n = 0 := by
    simpa only [smul_eq_mul] using (middle_mkQ_zero_iff ((2 : ℤ) • n)).mp hn
  exact (mul_eq_zero.mp hmul).resolve_left (by decide)

/-- **The actual integral factor row is nonsplit.**
A section would lift the nonzero final two-torsion class to a two-torsion
middle element. The middle element is zero, contradicting the section identity.

Source: derived here.
-/
theorem original_row_nonsplit : ¬ Nonempty (submoduleFactorRow nested).Splitting := by
  rintro ⟨s⟩
  let y := s.s oneFinal
  have h2y : (2 : ℤ) • y = 0 := by
    change (2 : ℤ) • s.s oneFinal = 0
    rw [← s.s.hom.map_smul, oneFinal_two_zero, map_zero]
  have hy := middle_two_zero y h2y
  have hs := congrArg (fun f : (submoduleFactorRow nested).X₃ ⟶
    (submoduleFactorRow nested).X₃ => f oneFinal) s.s_g
  change Submodule.factor nested y = oneFinal at hs
  rw [hy, map_zero] at hs
  exact oneFinal_nonzero hs.symm

/-- **Every original integer scalar preserves the actual parity kernel.**
This is the submodule scalar law for the original linear coefficient map.

Source: derived here.
-/
theorem scalar_preserves_Q (n : ℤ) : Q ≤ Q.comap (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) :=
  fun _ hx => Q.smul_mem n hx

/-- **Original integer coefficients induce the actual native factor-row maps.**
The containments are earned for the original zero and parity-kernel submodules.

Source: derived here.
-/
def coefficient (n : ℤ) : submoduleFactorRow nested ⟶ submoduleFactorRow nested :=
  submoduleFactorRowMap nested nested (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    bot_le (scalar_preserves_Q n)

/-- **The actual middle coefficient map is integer scalar multiplication on the original quotient.**
Its value follows from native quotient representatives and linearity.

Source: derived here.
-/
theorem coefficient_middle_apply (n : ℤ) (x : ℤ ⧸ P) :
    (coefficient n).τ₂ x = n • x := by
  obtain ⟨m, rfl⟩ := P.mkQ_surjective x
  exact P.mkQ.map_smul n m

/-- **The actual final coefficient map is the same original integer scalar action.**
No quotient-model identification is used to read it.

Source: derived here.
-/
theorem coefficient_final_apply (n : ℤ) (x : ℤ ⧸ Q) :
    (coefficient n).τ₃ x = n • x := by
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  exact Q.mkQ.map_smul n m

/-- **The actual scalar-two final coefficient is zero on the entire original quotient.**
Every representative two times an integer belongs to the actual parity kernel.

Source: derived here.
-/
theorem coefficient_two_final_zero : (coefficient 2).τ₃ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  apply Submodule.Quotient.mk_eq_zero.mpr
  simpa only [smul_eq_mul, mul_comm] using Q.smul_mem m two_mem_Q

/-- **The actual scalar-three final coefficient is the original identity.**
Its representative differs from the original integer by an element of `Q`.

Source: derived here.
-/
theorem coefficient_three_final_id : (coefficient 3).τ₃ = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  apply Submodule.Quotient.eq.mpr
  have he : (3 : ℤ) * m - m = m * 2 := by omega
  rw [smul_eq_mul, he]
  simpa only [smul_eq_mul] using Q.smul_mem m two_mem_Q

/-- **The original scalar-two middle coefficient is injective.**
The difference of two equal images is the original middle two-torsion element.

Source: derived here.
-/
theorem coefficient_two_middle_injective : Function.Injective (coefficient 2).τ₂ := by
  intro x y hxy
  have he : (2 : ℤ) • x = (2 : ℤ) • y := by
    simpa only [coefficient_middle_apply] using hxy
  exact sub_eq_zero.mp (middle_two_zero (x - y) (by rw [smul_sub, he, sub_self]))

section NativeBoundary

variable [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]

/-- **The original integral factor row has a genuinely nonzero native positive boundary.**
Its short exactness is earned from nesting and its nonsplitting is proved above.

Source: derived here.
-/
theorem original_boundary_nonzero : (submoduleFactorRow_shortExact nested).singleδ ≠ 0 :=
  singleDelta_ne_zero_of_nonsplit (submoduleFactorRow_shortExact nested) original_row_nonsplit

/-- **The actual first scalar-two coefficient annihilates the native original boundary.**
Native naturality and the proved whole zero final coefficient give the equation.

Source: derived here.
-/
theorem original_boundary_two_zero :
    (submoduleFactorRow_shortExact nested).singleδ ≫
      ((singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 2).τ₁)⟦(1 : ℤ)⟧' = 0 := by
  have hn := submoduleFactorRow_singleDelta_naturality nested nested
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) bot_le (scalar_preserves_Q 2)
  change (submoduleFactorRow_shortExact nested).singleδ ≫
      ((singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 2).τ₁)⟦(1 : ℤ)⟧' =
    (singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 2).τ₃ ≫
      (submoduleFactorRow_shortExact nested).singleδ at hn
  simpa only [coefficient_two_final_zero, Functor.map_zero, Category.zero_comp] using hn

/-- **The actual first scalar-three coefficient fixes the same nonzero native boundary.**
The final coefficient is the original identity, so native naturality fixes it.

Source: derived here.
-/
theorem original_boundary_three_fixed :
    (submoduleFactorRow_shortExact nested).singleδ ≫
      ((singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₁)⟦(1 : ℤ)⟧' =
      (submoduleFactorRow_shortExact nested).singleδ := by
  have hn := submoduleFactorRow_singleDelta_naturality nested nested
    ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) bot_le (scalar_preserves_Q 3)
  change (submoduleFactorRow_shortExact nested).singleδ ≫
      ((singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₁)⟦(1 : ℤ)⟧' =
    (singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₃ ≫
      (submoduleFactorRow_shortExact nested).singleδ at hn
  simpa only [coefficient_three_final_id, Functor.map_id, Category.id_comp] using hn

end NativeBoundary

end MathlibExtTest.SubmoduleFactorIntegralBoundary
