/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientExactnessConditions
public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyKernelContainment

/-!
# Original short exact rows carrying actual operator-family kernels

For genuine short exact S over an arbitrary ring, actual operator families
on its three original objects and target-to-source selectors intertwine its
maps. The first ambient injection and a surjective first selector earn the
first common-kernel preimage equality. The last common-kernel image equality
is equivalent to the actual original lifting condition through S.g.
These data earn both the kernel and quotient short exact rows, with no
expected row or quotient model supplied.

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

/-- **Actual family intertwiners make the original common kernels compatible with the row.**
For genuine S, a,b,c,r,s,hf,hg, each map preserves the corresponding
simultaneous kernel by its actual original family square. These are precisely
the two containments needed by the native restricted and quotient row constructors.
No kernel row exactness or lifting outcome is assumed here.

Source: derived here.
-/
theorem operatorFamilyRow_kernel_compatible :
    ((⨅ j, (a j).ker) ≤ (⨅ k, (b k).ker).comap S.f.hom) ∧
      ((⨅ k, (b k).ker) ≤ (⨅ l, (c l).ker).comap S.g.hom) :=
  ⟨familyIntertwiner_kernel_containment a b r S.f.hom hf,
    familyIntertwiner_kernel_containment b c s S.g.hom hg⟩

/-- **The original first injection and surjective family selector earn exact kernel preimage.**
For genuine S and r:K→J surjective, the actual first family square and
injectivity of S.f imply (⋂ker b).comap S.f=⋂ker a. Every original source
operator equation is recovered through r; no expected kernel preimage is supplied.

Source: derived here.
-/
theorem operatorFamilyRow_first_kernel_preimage (hr : Function.Surjective r) :
    (⨅ k, (b k).ker).comap S.f.hom = ⨅ j, (a j).ker := by
  apply Submodule.ext
  intro x
  exact familyIntertwiner_mem_simultaneousKernel_iff a b r S.f.hom hf hr
    hS.moduleCat_injective_f x

/-- **The final common-kernel image equality is exactly original common-kernel lifting.**
For the actual family row, S.g maps ⋂ker b into ⋂ker c. Equality of that
image with ⋂ker c is equivalent to: every original x₃ in the final common
kernel has an actual x₂ in the middle common kernel with S.g(x₂)=x₃.
This is a structural lifting hypothesis, not the desired quotient ShortExact conclusion.

Source: derived here.
-/
theorem operatorFamilyRow_last_kernel_image_iff_lift :
    (⨅ k, (b k).ker).map S.g.hom = (⨅ l, (c l).ker) ↔
      ∀ x₃ : S.X₃, x₃ ∈ (⨅ l, (c l).ker) →
        ∃ x₂ : S.X₂, x₂ ∈ (⨅ k, (b k).ker) ∧ S.g x₂ = x₃ := by
  constructor
  · intro hi x₃ hx₃
    rw [← hi] at hx₃
    rcases hx₃ with ⟨x₂, hx₂, he⟩
    exact ⟨x₂, hx₂, he⟩
  · intro hl
    apply le_antisymm
    · rintro x₃ ⟨x₂, hx₂, rfl⟩
      exact (operatorFamilyRow_kernel_compatible a b c r s hf hg).2 hx₂
    · intro x₃ hx₃
      obtain ⟨x₂, hx₂, he⟩ := hl x₃ hx₃
      exact ⟨x₂, hx₂, he⟩

/-- **Actual family selectors and final kernel lifting earn the original kernel short exact row.**
For genuine S, surjective r and the actual final common-kernel lifting condition,
the three common kernels form a short exact restricted row. The first preimage
is earned from original injectivity and family reflection; final surjectivity is
the original kernel lift, with no supplied expected kernel SES.

Source: derived here.
-/
theorem operatorFamilyRow_kernel_shortExact (hr : Function.Surjective r)
    (hl : ∀ x₃ : S.X₃, x₃ ∈ (⨅ l, (c l).ker) →
      ∃ x₂ : S.X₂, x₂ ∈ (⨅ k, (b k).ker) ∧ S.g x₂ = x₃) :
    (compatibleSubmoduleRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
      (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
      (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).ShortExact :=
  compatibleSubmoduleRow_shortExact hS _ _ _
    (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
    (operatorFamilyRow_kernel_compatible a b c r s hf hg).2
    (operatorFamilyRow_first_kernel_preimage hS a b r hf hr)
    ((operatorFamilyRow_last_kernel_image_iff_lift a b c r s hf hg).mpr hl)

/-- **The same actual family data earn the original quotient short exact row.**
For genuine S, surjective r and actual final kernel lifting, the native quotient
row by the three original common kernels is short exact. The exact same
structural preimage/image conditions give its first mono and middle exactness;
original S.g supplies quotient last surjectivity, with no quotient model premise.

Source: derived here.
-/
theorem operatorFamilyRow_quotient_shortExact (hr : Function.Surjective r)
    (hl : ∀ x₃ : S.X₃, x₃ ∈ (⨅ l, (c l).ker) →
      ∃ x₂ : S.X₂, x₂ ∈ (⨅ k, (b k).ker) ∧ S.g x₂ = x₃) :
    (compatibleQuotientRow (S := S) (⨅ j, (a j).ker) (⨅ k, (b k).ker) (⨅ l, (c l).ker)
      (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
      (operatorFamilyRow_kernel_compatible a b c r s hf hg).2).ShortExact :=
  compatibleQuotientRow_shortExact hS _ _ _
    (operatorFamilyRow_kernel_compatible a b c r s hf hg).1
    (operatorFamilyRow_kernel_compatible a b c r s hf hg).2
    (operatorFamilyRow_first_kernel_preimage hS a b r hf hr)
    ((operatorFamilyRow_last_kernel_image_iff_lift a b c r s hf hg).mpr hl)

end CategoryTheory.ShortComplex
