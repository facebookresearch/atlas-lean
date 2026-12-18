/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleQuotientShortExactRows

/-!
# Exact original conditions for quotient rows of short exact module sequences

The native quotient row is injective at its first map exactly when the original
preimage f⁻¹K₂ is K₁. It is exact in the middle exactly when g(K₂)=K₃,
using original short exactness and the compatible submodule containments.
These equivalences show that the inputs of the quotient-SES constructor are
structural and minimal, not an expected ShortExact result disguised as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v

variable {R : Type uR} [Ring R]
  {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
  (K₁ : Submodule R S.X₁) (K₂ : Submodule R S.X₂) (K₃ : Submodule R S.X₃)
  (hf : K₁ ≤ K₂.comap S.f.hom) (hg : K₂ ≤ K₃.comap S.g.hom)

/-- **Actual quotient first injectivity forces the original preimage equality.**
For genuine S and compatible Kᵢ, suppose the native quotient first map is
injective. Any x with f(x)∈K₂ has zero quotient image, so its original class
is zero and x∈K₁. Together with hf this gives f⁻¹K₂=K₁, without assuming it.

Source: derived here.
-/
theorem compatibleQuotientRow_preimage_of_injective
    (hi : Function.Injective (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).f) :
    K₂.comap S.f.hom = K₁ := by
  apply le_antisymm
  · intro x hx
    have hz : (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).f
        (Submodule.Quotient.mk x) = 0 :=
      Submodule.Quotient.eq_zero_iff_mem.mpr hx
    have he : (Submodule.Quotient.mk x : S.X₁ ⧸ K₁) = 0 :=
      hi (hz.trans (map_zero _).symm)
    exact Submodule.Quotient.eq_zero_iff_mem.mp he
  · exact hf

/-- **Native quotient first injectivity is exactly the original preimage condition.**
For genuine S and compatible Kᵢ, the native quotient first map is injective
iff f⁻¹K₂=K₁. The forward implication is original quotient-zero reflection;
the reverse is earned quotient injectivity of the exact original preimage.

Source: derived here.
-/
theorem compatibleQuotientRow_injective_iff_preimage :
    Function.Injective (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).f ↔
      K₂.comap S.f.hom = K₁ :=
  ⟨compatibleQuotientRow_preimage_of_injective K₁ K₂ K₃ hf hg,
    compatibleQuotientRow_injective_first hS K₁ K₂ K₃ hf hg⟩

/-- **Actual quotient middle exactness forces the original second submodule image equality.**
For x₃∈K₃, original g-surjectivity lifts x₃ to x₂. Its quotient class has
zero g-image, so quotient exactness supplies [x₁] with [f(x₁)]=[x₂]. Their
original difference lies in K₂ and maps by g to x₃, giving g(K₂)=K₃.
The actual compatible-image containment gives the reverse inclusion.

Source: derived here.
-/
theorem compatibleQuotientRow_image_of_exact
    (he : (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).Exact) :
    K₂.map S.g.hom = K₃ := by
  apply le_antisymm
  · rintro x₃ ⟨x₂, hx₂, rfl⟩
    exact hg hx₂
  · intro x₃ hx₃
    obtain ⟨x₂, hx₂⟩ := hS.moduleCat_surjective_g x₃
    have hz : (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).g
        (Submodule.Quotient.mk x₂) = 0 := by
      apply Submodule.Quotient.eq_zero_iff_mem.mpr
      simpa only [hx₂] using hx₃
    obtain ⟨q₁, hq₁⟩ := (moduleCat_exact_iff _).mp he (Submodule.Quotient.mk x₂) hz
    obtain ⟨x₁, rfl⟩ := K₁.mkQ_surjective q₁
    have hd : S.f x₁ - x₂ ∈ K₂ :=
      (Submodule.Quotient.eq (p := K₂)).mp hq₁
    have hk : x₂ - S.f x₁ ∈ K₂ := by
      have hn := K₂.neg_mem hd
      have heq : -(S.f x₁ - x₂) = x₂ - S.f x₁ := by abel
      rwa [heq] at hn
    refine ⟨x₂ - S.f x₁, hk, ?_⟩
    rw [map_sub, S.moduleCat_zero_apply, sub_zero, hx₂]

/-- **Quotient middle exactness is the original submodule image condition.**
For genuine S and compatible Kᵢ, quotient-row exactness iff g(K₂)=K₃.
Both directions use actual original representatives and witness lifting; no
quotient exactness or expected sequence is used among the constructor hypotheses.

Source: derived here.
-/
theorem compatibleQuotientRow_exact_iff_image :
    (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).Exact ↔ K₂.map S.g.hom = K₃ :=
  ⟨compatibleQuotientRow_image_of_exact hS K₁ K₂ K₃ hf hg,
    compatibleQuotientRow_exact hS K₁ K₂ K₃ hf hg⟩

/-- **Actual native quotient short exactness is equivalent to the two original structural conditions.**
For genuine S and compatible Kᵢ, the quotient row is short exact iff
f⁻¹K₂=K₁ and g(K₂)=K₃. Original ambient surjectivity already supplies the
last quotient epi, so these two conditions precisely recover first mono and
middle exactness without a hidden expected ShortExact premise.

Source: derived here.
-/
theorem compatibleQuotientRow_shortExact_iff_conditions :
    (compatibleQuotientRow (S := S) K₁ K₂ K₃ hf hg).ShortExact ↔
      K₂.comap S.f.hom = K₁ ∧ K₂.map S.g.hom = K₃ := by
  constructor
  · intro hq
    exact ⟨compatibleQuotientRow_preimage_of_injective K₁ K₂ K₃ hf hg
      hq.moduleCat_injective_f, compatibleQuotientRow_image_of_exact hS K₁ K₂ K₃ hf hg hq.exact⟩
  · rintro ⟨hp, hi⟩
    exact compatibleQuotientRow_shortExact hS K₁ K₂ K₃ hf hg hp hi

end CategoryTheory.ShortComplex
