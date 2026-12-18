/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.SourceKernelZModFourBoundaryData
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelGradedObstruction

/-!
# Genuine positive-by-positive kernel products killed by a mono

The published ZMod-four powers give actual nonzero products in the original
two-coordinate residue source kernel. The mono inclusion into the regular
module kills each of these products. Their native cokernel-boundary witness
is the original preceding power, retaining the two positive degrees.

No nonzero product or target reflection conclusion is a proof premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.Ext
open MathlibExtTest.ZModFourPositiveYoneda

namespace MathlibExtTest.SourceKernelZModFourBoundary

local instance : HasExt.{0} (ModuleCat.{0} R) := CategoryTheory.hasExt_of_enoughProjectives

/-- **The actual original kernel coordinate retains the published graded power product.**
For `R = ZMod 4`, \(V=\bar R\oplus\bar R\) and any native degrees `p,q`,
\(k_p\varepsilon^q=k_{p+q}\).

Source: the existing source-extension product law and published power composition.
-/
theorem positiveKernel_product (p q : ℕ) :
    sourceKernelRightComp leftRetract p (selfPower q) rfl (positiveKernel p) =
      positiveKernel (p + q) := by
  apply Subtype.ext
  change (sourceExtension rightRetract p residue (selfPower p)).comp (selfPower q) rfl =
    sourceExtension rightRetract (p + q) residue (selfPower (p + q))
  rw [← sourceExtension_comp, selfPower_comp]

/-- **The original positive-by-positive source-kernel product is nonzero.**
For the published residue self-extension over \(R=\mathbb Z/4\),
\(k_{p+1}\varepsilon^{q+1}=k_{(p+1)+(q+1)}\ne0\).
Both factors have actual positive degrees.

Source: the original product formula and published nonzero powers.
-/
theorem positiveKernel_positive_product_ne_zero (p q : ℕ) :
    sourceKernelRightComp leftRetract (p + 1) (selfPower (q + 1)) rfl
      (positiveKernel (p + 1)) ≠ 0 := by
  rw [positiveKernel_product]
  simpa only [Nat.add_assoc] using positiveKernel_ne_zero ((p + 1) + q)

/-- **The actual mono inclusion kills the same nonzero positive-by-positive product.**
For the original self-extension inclusion \(i:\bar R\hookrightarrow R\),
\(C_i(k_{p+1}\varepsilon^{q+1})=0\) in the actual degree `(p+1)+(q+1)`.

Source: the original positive kernel product and native inclusion value.
-/
theorem positiveKernel_positive_product_inclusion_zero (p q : ℕ) :
    sourceKernelCoefficient leftRetract ((p + 1) + (q + 1)) injection
      (sourceKernelRightComp leftRetract (p + 1) (selfPower (q + 1)) rfl
        (positiveKernel (p + 1))) = 0 := by
  rw [positiveKernel_product]
  simpa only [Nat.add_assoc] using positiveKernel_inclusion_zero ((p + 1) + q)

/-- **The original positive product has its actual preceding cokernel-boundary witness.**
For \(R=\mathbb Z/4\), the published self-extension gives
\(k_{(p+1)+q}[S]=k_{p+1}\varepsilon^{q+1}\).
The degree witness is `((p+1)+q)+1=(p+1)+(q+1)`.

Source: the original boundary formula and graded power product.
-/
theorem positiveKernel_product_boundary_witness (p q : ℕ) :
    sourceKernelRightComp leftRetract ((p + 1) + q) selfClass
      (Nat.add_assoc (p + 1) q 1) (positiveKernel ((p + 1) + q)) =
      sourceKernelRightComp leftRetract (p + 1) (selfPower (q + 1)) rfl
        (positiveKernel (p + 1)) := by
  rw [positiveKernel_product]
  have h := positiveKernel_boundary ((p + 1) + q)
  simpa only [Nat.add_assoc] using h

/-- **The new graded obstruction lift is attained on the actual positive kernel class.**
For the published \(R=\mathbb Z/4\) self-extension and `p,q`, the killed
`k_{p+1}` has a native lift `a` with \(a[S]=k_{p+1}\) and
\(k_{p+1}\varepsilon^{q+1}=a([S]\varepsilon^{q+1})\).

Source: the new generic obstruction lift instantiated with the original nonzero data.
-/
theorem actual_positive_product_obstruction_lift (p q : ℕ) :
    ∃ a : sourceKernel leftRetract p residue,
      sourceKernelRightComp leftRetract p selfClass rfl a = positiveKernel (p + 1) ∧
        sourceKernelRightComp leftRetract (p + 1) (selfPower (q + 1)) rfl
            (positiveKernel (p + 1)) =
          sourceKernelRightComp leftRetract p (selfClass.comp (selfPower (q + 1)) rfl)
            (Nat.add_assoc p 1 (q + 1)).symm a := by
  exact SourceKernelExact.right_product_obstruction_lift leftRetract
    residueSelfExtension_shortExact (positiveKernel (p + 1)) (selfPower (q + 1))
    (positiveKernel_inclusion_zero p)

/-- **The original right factor has a nonzero native extension-class obstruction.**
For the published self-extension over \(R=\mathbb Z/4\),
\([S]\varepsilon^{q+1}=\varepsilon^{q+2}\ne0\).
The positive-by-positive product therefore does not meet the zero-obstruction criterion.

Source: published power composition and nonzero powers.
-/
theorem positive_right_factor_obstruction_ne_zero (q : ℕ) :
    selfClass.comp (selfPower (q + 1)) rfl ≠ 0 := by
  have h1 : selfPower 1 = selfClass := degreeOneYonedaPower_one selfClass
  have hp := selfPower_comp 1 (q + 1)
  rw [h1] at hp
  rw [hp]
  simpa only [Nat.add_comm, Nat.add_assoc] using selfPower_positive_ne_zero (q + 1)

end MathlibExtTest.SourceKernelZModFourBoundary
