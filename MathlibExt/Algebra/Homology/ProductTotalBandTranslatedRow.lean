/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailColumnReader
public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage

/-!
# The adjacent computed band and the original translated physical column

The adjacent band has the single original resolution coordinate p. Its
original diagonal differential is the differential of the native column
restricted along the integer translation. The actual product projection
therefore gives a cochain isomorphism with the same translated physical row.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalTranslatedFamily_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) :=
  productTotalNatHasProduct M hneg n

/-- The original adjacent-band projection is the actual translated-column chain chart. -/
def productTotalNativeBandTranslatedRowIso (p : ℕ) :
    productTotalNativeBand M hneg p (p + 1) ≅
      (M.resolutionLayerTranslatedRow (p : ℤ)).unop :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => productUniqueIso
      (fun k : Pi.finiteBandIndex p (p + 1) => productTotalNatFamily M n k.1.val))
    (fun n n' hnn' => by
      have h : n + 1 = n' := hnn'
      subst n'
      change Pi.π (fun k : Pi.finiteBandIndex p (p + 1) =>
          productTotalNatFamily M n k.1.val) (productTotalAdjacentBandIndex p) ≫
          (productTotalOriginalColumn M p).d (n - (p : ℤ)) (n + 1 - (p : ℤ)) =
        (productTotalNativeBand M hneg p (p + 1)).d n (n + 1) ≫
          Pi.π (fun k : Pi.finiteBandIndex p (p + 1) =>
            productTotalNatFamily M (n + 1) k.1.val) (productTotalAdjacentBandIndex p)
      exact (productTotalNativeBand_d_column M hneg p n).symm)

/-- Every chain component is the original single-band product projection. -/
@[simp]
theorem productTotalNativeBandTranslatedRowIso_hom_f (p : ℕ) (n : ℤ) :
    (productTotalNativeBandTranslatedRowIso M hneg p).hom.f n =
      Pi.π (fun k : Pi.finiteBandIndex p (p + 1) => productTotalNatFamily M n k.1.val)
        (productTotalAdjacentBandIndex p) := rfl

/-- Native homology of the actual translated-column chart retains the original row degree. -/
def productTotalNativeBandTranslatedRowHomologyIso (p : ℕ) (q : ℤ) :
    (productTotalNativeBand M hneg p (p + 1)).homology ((p : ℤ) + q) ≅
      (productTotalOriginalColumn M p).homology q :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) ((p : ℤ) + q)).mapIso
      (productTotalNativeBandTranslatedRowIso M hneg p) ≪≫
    M.dualResolutionTranslatedRowHomologyIso (p : ℤ) ((p : ℤ) + q) ≪≫
    eqToIso (congrArg (fun i => (productTotalOriginalColumn M p).homology i)
      (show (p : ℤ) + q - (p : ℤ) = q by omega))

end HomologicalComplex₂

