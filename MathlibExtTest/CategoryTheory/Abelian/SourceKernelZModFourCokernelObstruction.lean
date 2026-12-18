/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.SourceKernelZModFourPositiveProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelCanonicalImageObstruction

/-!
# A genuine positive obstruction from the cokernel of a mono

The original ZMod-four self-extension inclusion is mono and therefore has
zero native kernel. Its positive source-kernel classes nevertheless have
nonzero values killed by the coefficient inclusion. They cannot lift through
the kernel of the inclusion. The actual residue quotient is its cokernel,
and the preceding published power is their native cokernel-boundary witness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open MathlibExtTest.ZModFourPositiveYoneda

namespace MathlibExtTest.SourceKernelZModFourBoundary

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The original self-extension mono has zero native kernel.**
For the published \(i:\bar R\hookrightarrow R\) over `R = ZMod 4`,
the object \(\ker i\) is zero. Monicity is earned from the actual short exact sequence.

Source: native kernels of monos and the published short exact sequence.
-/
theorem original_inclusion_kernel_isZero : IsZero (kernel injection) := by
  letI : Mono injection := residueSelfExtension_shortExact.mono_f
  exact isZero_kernel_of_mono injection

/-- **The actual source-kernel groups targeting that zero kernel vanish in every degree.**
For the original residue biproduct retract and \(i:\bar R\hookrightarrow R\),
\(K_{\operatorname{inl}}^n(\ker i)=0\).

Source: the native zero-kernel identity and native Ext right identity.
-/
theorem original_inclusion_kernel_class_zero (n : ℕ)
    (k : sourceKernel leftRetract n (kernel injection)) : k = 0 := by
  have hid : (𝟙 (kernel injection)) = 0 := original_inclusion_kernel_isZero.eq_of_src _ _
  apply Subtype.ext
  have h := comp_mk₀_id k.val
  rw [hid, mk₀_zero, comp_zero] at h
  exact h.symm

/-- **The nonzero positive kernel class cannot come from the kernel of the original inclusion.**
For \(R=\mathbb Z/4\) and the actual \(k_{n+1}\ne0\),
there is no `a ∈ K_inlⁿ⁺¹(ker i)` with \(C_{\ker.\iota_i}(a)=k_{n+1}\).
The class is killed by `C_i`, so a kernel-only positive-degree criterion would fail.

Source: the actual zero kernel and published nonzero source-kernel class.
-/
theorem positiveKernel_no_original_kernel_lift (n : ℕ) :
    ¬ ∃ a : sourceKernel leftRetract (n + 1) (kernel injection),
      sourceKernelCoefficient leftRetract (n + 1) (kernel.ι injection) a =
        positiveKernel (n + 1) := by
  rintro ⟨a, ha⟩
  have hz := original_inclusion_kernel_class_zero (n + 1) a
  rw [hz, (sourceKernelCoefficient leftRetract (n + 1) (kernel.ι injection)).map_zero] at ha
  exact positiveKernel_ne_zero n ha.symm

/-- **The original residue quotient is an actual cokernel of the mono inclusion.**
For the published \(0\to\bar R\xrightarrow{i}R\xrightarrow{q}\bar R\to0\),
the original `q` satisfies the native cokernel universal property.

Source: the actual short exact sequence in the Abelian module category.
-/
theorem original_residue_is_cokernel :
    IsColimit (CokernelCofork.ofπ quotient injection_quotient) :=
  residueSelfExtension_shortExact.gIsCokernel

/-- **The killed nonzero positive class has the actual original cokernel-boundary witness.**
For \(R=\mathbb Z/4\), the original residue cokernel and self-extension class give
\(\exists a\in K_{\operatorname{inl}}^n(\bar R),\ a[S]=k_{n+1}\).
The witness is the original preceding power `k_n`.

Source: the published power boundary and actual residue cokernel.
-/
theorem positiveKernel_actual_cokernel_boundary (n : ℕ) :
    ∃ a : sourceKernel leftRetract n residue,
      sourceKernelRightComp leftRetract n selfClass rfl a = positiveKernel (n + 1) :=
  ⟨positiveKernel n, positiveKernel_boundary n⟩

end MathlibExtTest.SourceKernelZModFourBoundary
