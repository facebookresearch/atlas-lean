/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelSpectralSequence

/-!
# The original total under the computed kernel-tail model

The comparison of the actual interval diagrams is the identity at the
original top total and zero bottom. Consequently its full-interval
cohomology map preserves the native original-total reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject HomologicalComplex

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- The actual interval-model map is the identity on the original total endpoint. -/
@[simp]
theorem productTotalEIntTailModelIso_hom_top :
    (productTotalEIntTailModelIso M hneg).hom.app ⊤ = 𝟙 M.dualResolutionTotal := rfl

/-- The quotient-model comparison keeps the same native original-total cohomology reader. -/
@[reassoc]
theorem productTotalSpectralObjectModelIso_full (n : ℤ) :
    ((productTotalSpectralObjectModelIso M hneg).hom.hom n).app
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (productTotalKernelFullHomologyIso M hneg n).hom =
      (M.dualResolutionTailSpectralObjectFullIso n).hom := by
  let S := mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))
  let η := (productTotalEIntTailModelIso M hneg).hom
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) n
  change H.map ((intervalQuotientNatTrans η).app S) ≫
      H.map (cokernelZeroIsoTarget (X := (0 : CochainComplex C ℤ))
        (Y := M.dualResolutionTotal)).hom =
    H.map (cokernelZeroIsoTarget (X := (0 : CochainComplex C ℤ))
      (Y := M.dualResolutionTotal)).hom
  rw [← Functor.map_comp]
  congr 1
  apply (cancel_epi (cokernel.π (M.dualResolutionTailEIntFunctor.map S.hom))).1
  rw [← Category.assoc, intervalQuotientNatTrans_π, Category.assoc]
  change (𝟙 M.dualResolutionTotal) ≫ _ = _
  rw [Category.id_comp]

end HomologicalComplex₂
