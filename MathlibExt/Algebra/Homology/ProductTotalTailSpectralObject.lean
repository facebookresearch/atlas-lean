/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeTail
public import MathlibExt.Algebra.Homology.CountableProductBandNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexNaturality
public import Mathlib.Algebra.Homology.SpectralObject.Page
public meta import Mathlib.Tactic

/-!
# The spectral object of original unbounded product tails

The original unop total has a monomorphic integer tail diagram, with its
coordinates and finite earlier-row formulas supplied by the native total.
Its interval quotient spectral object is therefore defined without an
upper column bound. Each original interval quotient is the computed finite
band, with the original native total coordinate readout.

An adjacent integer interval gives the column object in the native
identity-ended E presentation. The native E-to-H comparison and the same
finite-band quotient chart give its original cohomology reader.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "F" => productTotalNativeTailFunctor M hneg

/-- The computed finite band of the original unop total between two natural cutoffs. -/
def productTotalNativeBand (l u : ℕ) : CochainComplex C ℤ := by
  letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
    fun k => productTotalNatHasProduct M hneg k
  exact HomologicalComplex.countableProductBand K
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg) l u

/-- The original monomorphic integer tails give their interval quotient spectral object. -/
def productTotalNativeSpectralObject :
    CategoryTheory.Abelian.SpectralObject C (OrderDual ℤ) :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram F
    (fun {_ _} f => productTotalNativeTailFunctor_map_mono M hneg f)

/-- The interval homology objects are the homology of the original native tail quotients. -/
theorem productTotalNativeSpectralObject_H_obj (n : ℤ)
    (S : ComposableArrows (OrderDual ℤ) 1) :
    ((productTotalNativeSpectralObject M hneg).H n).obj S =
      (cokernel (F.map S.hom)).homology n := rfl

private theorem productTotalTailDepth_le {i j : OrderDual ℤ} (f : i ⟶ j) :
    (j : ℤ).toNat ≤ (i : ℤ).toNat := by
  have h : (j : ℤ) ≤ (i : ℤ) := leOfHom f
  omega

/-- The original interval quotient is its computed finite-band cochain complex. -/
def productTotalTailIntervalQuotientIso (S : ComposableArrows (OrderDual ℤ) 1) :
    cokernel (F.map S.hom) ≅
      productTotalNativeBand M hneg ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat) := by
  letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
    fun k => productTotalNatHasProduct M hneg k
  let h : (S.obj' 1 : ℤ).toNat ≤ (S.obj' 0 : ℤ).toNat := by
    exact productTotalTailDepth_le S.hom
  exact HomologicalComplex.countableProductTailQuotientIso K
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg)
    ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat) h

/-- The canonical interval chart retains projection from the original upper tail. -/
@[reassoc (attr := simp)]
theorem productTotalTailIntervalQuotientIso_π_hom
    (S : ComposableArrows (OrderDual ℤ) 1) :
    letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
      fun k => productTotalNatHasProduct M hneg k
    cokernel.π (F.map S.hom) ≫ (productTotalTailIntervalQuotientIso M hneg S).hom =
      HomologicalComplex.countableProductBandProjection K
        (productTotalNatFamily M) (productTotalNatTermIso M hneg)
        (productTotalNatDiagonal M) (productTotalNatEarlier M)
        (productTotalNatDifferential_rows M hneg)
        ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat) := by
  letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
    fun k => productTotalNatHasProduct M hneg k
  exact HomologicalComplex.countableProductTailQuotientIso_π_hom K
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg)
    ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat) (productTotalTailDepth_le S.hom)

/-- Each original interval homology object is the homology of its computed finite band. -/
def productTotalTailIntervalHomologyIso (n : ℤ)
    (S : ComposableArrows (OrderDual ℤ) 1) :
    ((productTotalNativeSpectralObject M hneg).H n).obj S ≅
      (productTotalNativeBand M hneg ((S.obj' 1 : ℤ).toNat)
        ((S.obj' 0 : ℤ).toNat)).homology n :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso
    (productTotalTailIntervalQuotientIso M hneg S)

/-- The original quotient coordinate is the original tail inclusion followed by the
native total cell projection, before homology. -/
theorem productTotalTailIntervalQuotientIso_original_coordinate
    (S : ComposableArrows (OrderDual ℤ) 1) (n : ℤ)
    (r : Pi.finiteBandIndex ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat)) :
    letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
      fun k => productTotalNatHasProduct M hneg k
    (cokernel.π (F.map S.hom)).f n ≫
        (productTotalTailIntervalQuotientIso M hneg S).hom.f n ≫ Pi.π _ r =
      (kernel.ι (HomologicalComplex.countableProductPrefixProjection K
        (productTotalNatFamily M) (productTotalNatTermIso M hneg)
        (productTotalNatDiagonal M) (productTotalNatEarlier M)
        (productTotalNatDifferential_rows M hneg) ((S.obj' 1 : ℤ).toNat))).f n ≫
      productTotalNatProjection M n r.1.val := by
  letI : ∀ k : ℤ, HasProduct (productTotalNatFamily M k) :=
    fun k => productTotalNatHasProduct M hneg k
  have h := HomologicalComplex.countableProductTailQuotientXIso_π K
    (productTotalNatFamily M) (productTotalNatTermIso M hneg)
    (productTotalNatDiagonal M) (productTotalNatEarlier M)
    (productTotalNatDifferential_rows M hneg)
    ((S.obj' 1 : ℤ).toNat) ((S.obj' 0 : ℤ).toNat)
    (productTotalTailDepth_le S.hom) n r
  simpa only [productTotalTailIntervalQuotientIso,
    HomologicalComplex.countableProductTailQuotientXIso, Functor.mapIso_hom,
    HomologicalComplex.eval_map, Category.assoc, productTotalNatTermIso_hom_π] using h

/-- The original adjacent integer arrow defining resolution column p. -/
def productTotalAdjacentTailArrow (p : ℕ) :
    (((p + 1 : ℕ) : ℤ) : OrderDual ℤ) ⟶ ((p : ℤ) : OrderDual ℤ) :=
  homOfLE (show (p : ℤ) ≤ ((p + 1 : ℕ) : ℤ) by omega)

/-- The native identity-ended E object of the original adjacent interval. -/
def productTotalNativeE1Column (p : ℕ) (n : ℤ) : C :=
  (productTotalNativeSpectralObject M hneg).E (𝟙 _)
    (productTotalAdjacentTailArrow p) (𝟙 _) (n - 1) n (n + 1) (by omega) (by omega)

/-- The native column E object reads through the same adjacent finite-band quotient. -/
def productTotalNativeE1ColumnBandIso (p : ℕ) (n : ℤ) :
    productTotalNativeE1Column M hneg p n ≅
      (productTotalNativeBand M hneg p (p + 1)).homology n := by
  exact (productTotalNativeSpectralObject M hneg).EIsoH
    (productTotalAdjacentTailArrow p) (n - 1) n (n + 1) (by omega) (by omega) ≪≫
    productTotalTailIntervalHomologyIso M hneg n
      (mk₁ (productTotalAdjacentTailArrow p))

/-- The column reader is the native E-to-H map followed by homology of the original
adjacent interval quotient chart. -/
@[simp]
theorem productTotalNativeE1ColumnBandIso_hom (p : ℕ) (n : ℤ) :
    (productTotalNativeE1ColumnBandIso M hneg p n).hom =
      ((productTotalNativeSpectralObject M hneg).EIsoH
        (productTotalAdjacentTailArrow p) (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
      HomologicalComplex.homologyMap
        (productTotalTailIntervalQuotientIso M hneg
          (mk₁ (productTotalAdjacentTailArrow p))).hom n := rfl

end HomologicalComplex₂

