/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OperatorFamilyShortExactKernelQuotientRows

/-!
# The actual original obstruction to last common-kernel lifting

For a genuine short exact operator-family row, the restricted last map takes
the middle common kernel into the final common kernel. Its native cokernel
is the actual final-kernel quotient by those original restricted images.
A final common-kernel element lifts exactly when its cokernel class is zero.
The obstruction map vanishes precisely for actual common-kernel surjectivity,
which is the additional structural input of the earned kernel/quotient SES.
No expected δ, quotient model or lifting conclusion is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

open MathlibExt.RelationKernelLattice

universe uR v uJ uK uL

variable {R : Type uR} [Ring R]
  {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
  {J : Type uJ} {K : Type uK} {L : Type uL}
  (a : J → Module.End R S.X₁) (b : K → Module.End R S.X₂)
  (c : L → Module.End R S.X₃) (r : K → J) (s : L → K)
  (hf : ∀ k, S.f.hom.comp (a (r k)) = (b k).comp S.f.hom)
  (hg : ∀ l, S.g.hom.comp (b (s l)) = (c l).comp S.g.hom)

/-- **The original final common-kernel element has its actual native cokernel obstruction.**
For x₃ in ⋂ker c, take its class modulo the range of the actual restricted
S.g:⋂ker b→⋂ker c. This original quotient is the preferred native cokernel
model and does not assume the restricted last map surjective or the kernel row short exact.

Source: derived here.
-/
def operatorFamilyKernelLiftObstruction
    (x₃ : ⨅ l, (c l).ker) :
    (⨅ l, (c l).ker) ⧸
      (compatibleSubmoduleRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
        (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
        (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).g.hom.range :=
  Submodule.Quotient.mk x₃

/-- **Zero actual obstruction is exactly lifting through the original middle common kernel.**
For x₃ in the final common kernel, its obstruction class is zero iff there
exists actual x₂∈⋂ker b with S.g(x₂)=x₃. Native quotient-zero membership
and the restricted-map range witness give both directions; no expected lifting
or kernel-row exactness conclusion is supplied.

Source: derived here.
-/
theorem operatorFamilyKernelLiftObstruction_eq_zero_iff
    (x₃ : ⨅ l, (c l).ker) :
    operatorFamilyKernelLiftObstruction a b c r s hf hg x₃ = 0 ↔
      ∃ x₂ : S.X₂, x₂ ∈ (⨅ k, (b k).ker) ∧ S.g x₂ = x₃ := by
  rw [operatorFamilyKernelLiftObstruction, Submodule.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨x₂, hx₂⟩
    exact ⟨x₂, x₂.property, congrArg Subtype.val hx₂⟩
  · rintro ⟨x₂, hx₂, he⟩
    exact ⟨⟨x₂, hx₂⟩, Subtype.ext he⟩

/-- **Vanishing of every actual obstruction is exactly final common-kernel image equality.**
For the original row, all final common-kernel classes have zero obstruction iff
S.g maps ⋂ker b onto ⋂ker c. This is the actual submodule image condition
needed for both earned short exact rows, not a renamed quotient-SES conclusion.

Source: derived here.
-/
theorem operatorFamilyKernelLiftObstruction_all_zero_iff_image :
    (∀ x₃, operatorFamilyKernelLiftObstruction a b c r s hf hg x₃ = 0) ↔
      (⨅ k, (b k).ker).map S.g.hom = (⨅ l, (c l).ker) := by
  rw [operatorFamilyRow_last_kernel_image_iff_lift]
  constructor
  · intro hz x₃ hx₃
    exact (operatorFamilyKernelLiftObstruction_eq_zero_iff a b c r s hf hg
      ⟨x₃, hx₃⟩).mp (hz ⟨x₃, hx₃⟩)
  · intro hl x₃
    exact (operatorFamilyKernelLiftObstruction_eq_zero_iff a b c r s hf hg x₃).mpr
      (hl x₃ x₃.property)

/-- **The actual original obstruction is the native categorical cokernel projection in its model.**
For the restricted last map G:⋂ker b→⋂ker c, native cokernelIsoRangeQuotient
identifies cokernel G with finalKernel/range G. Its π formula is exactly the
original obstruction class, retaining the actual original restricted map and carriers.

Source: derived here.
-/
theorem operatorFamilyKernelLiftObstruction_native_cokernel :
    cokernel.π
        (compatibleSubmoduleRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).g ≫
      (ModuleCat.cokernelIsoRangeQuotient
        (compatibleSubmoduleRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).g).hom =
      ModuleCat.ofHom
        (compatibleSubmoduleRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
          (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).g.hom.range.mkQ :=
  ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _

end CategoryTheory.ShortComplex
