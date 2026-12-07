/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Relative spectra of truncated polynomial algebras

The locus `D_order(n)` represents the relative spectrum of polynomials in `n` variables
modulo the `(order + 1)`st power of the full variable ideal. A generalized point sends
each variable to the corresponding locus coordinate. Every word of length `order + 1`
is killed, including words with repeated indices. In order one this is the pairwise
infinitesimal locus, not just the product of the individual square-zero loci.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.WeilSpectrum

open MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped CommRingObj RingObj Pointwise

/-- The external algebra obtained by truncating at the indicated total degree. -/
abbrev TruncatedPolynomial (k : Type*) [CommRing k] (order n : ℕ) :=
  MvPolynomial (Fin n) k ⧸ (MvPolynomial.idealOfVars (Fin n) k ^ (order + 1))

/-- The residue class of the indicated variable in the truncated algebra. -/
def truncatedPolynomialX (k : Type*) [CommRing k] (order n : ℕ) (i : Fin n) :
    TruncatedPolynomial k order n :=
  Ideal.Quotient.mkₐ k (MvPolynomial.idealOfVars (Fin n) k ^ (order + 1)) (MvPolynomial.X i)

private theorem prod_X_mem {k : Type*} [CommRing k] {order n : ℕ}
    (a : Fin (order + 1) → Fin n) :
    (∏ j, MvPolynomial.X (a j) : MvPolynomial (Fin n) k) ∈
      MvPolynomial.idealOfVars (Fin n) k ^ (order + 1) := by
  rw [MvPolynomial.idealOfVars, Ideal.span, Submodule.span_pow]
  exact Submodule.subset_span (Set.mem_pow_iff_prod.mpr
    ⟨fun j ↦ MvPolynomial.X (a j), fun j ↦ ⟨a j, rfl⟩, rfl⟩)

private theorem aeval_eq_zero_of_mem {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {order n : ℕ} (x : Fin n → A) (hx : ∀ a : Fin (order + 1) → Fin n, ∏ j, x (a j) = 0)
    (p : MvPolynomial (Fin n) k) (hp : p ∈ MvPolynomial.idealOfVars (Fin n) k ^ (order + 1)) :
    MvPolynomial.aeval x p = 0 := by
  let I := RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom
  have hI : MvPolynomial.idealOfVars (Fin n) k ^ (order + 1) ≤ I := by
    rw [MvPolynomial.idealOfVars, Ideal.span, Submodule.span_pow, Submodule.span_le]
    intro g hg
    obtain ⟨w, hw, rfl⟩ := Set.mem_pow_iff_prod.mp hg
    choose a ha using hw
    change MvPolynomial.aeval x (∏ j, w j) = 0
    rw [map_prod]
    simpa only [← ha, MvPolynomial.aeval_X] using hx a
  exact hI hp

private theorem algHom_ext_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {order n : ℕ} {f g : TruncatedPolynomial k order n →ₐ[k] A}
    (h : ∀ i, f (truncatedPolynomialX k order n i) = g (truncatedPolynomialX k order n i)) :
    f = g := Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext h)

private def quotientEval {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {order n : ℕ} (x : Fin n → A) (hx : ∀ a : Fin (order + 1) → Fin n, ∏ j, x (a j) = 0) :
    TruncatedPolynomial k order n →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x) (aeval_eq_zero_of_mem x hx)

private theorem quotientEval_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {order n : ℕ} (x : Fin n → A) (hx : ∀ a : Fin (order + 1) → Fin n, ∏ j, x (a j) = 0)
    (i : Fin n) : quotientEval (k := k) x hx (truncatedPolynomialX k order n i) = x i := by
  let ev : MvPolynomial (Fin n) k →ₐ[k] A := MvPolynomial.aeval x
  let J := MvPolynomial.idealOfVars (Fin n) k ^ (order + 1)
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J ev (aeval_eq_zero_of_mem x hx))
    (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)

private def wordPointEquiv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (order n : ℕ) :
    {x : Fin n → A // ∀ a : Fin (order + 1) → Fin n, ∏ j, x (a j) = 0} ≃
      (TruncatedPolynomial k order n →ₐ[k] A) where
  toFun x := quotientEval x.1 x.2
  invFun f := ⟨fun i ↦ f (truncatedPolynomialX k order n i), fun a ↦ by
    let π := Ideal.Quotient.mkₐ k (MvPolynomial.idealOfVars (Fin n) k ^ (order + 1))
    change (∏ j, (f.comp π) (MvPolynomial.X (a j))) = 0
    rw [← map_prod]
    change f (π (∏ j, MvPolynomial.X (a j))) = 0
    rw [show π (∏ j, MvPolynomial.X (a j)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (prod_X_mem a), map_zero]⟩
  left_inv x := Subtype.ext (funext fun i ↦ quotientEval_X x.1 x.2 i)
  right_inv f := algHom_ext_X fun i ↦ quotientEval_X _ _ i

private theorem wordPointEquiv_apply_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (order n : ℕ) (x : {x : Fin n → A // ∀ a : Fin (order + 1) → Fin n, ∏ j, x (a j) = 0})
    (i : Fin n) : wordPointEquiv order n x (truncatedPolynomialX k order n i) = x.1 i :=
  quotientEval_X x.1 x.2 i

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type w} [CommRing k] (scalars : k →+* (𝟙_ C ⟶ R))
  (order n : ℕ) [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (order + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations order n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (order + 1) → Fin n))]

/-- The actual locus `D_order(n)` represents the relative spectrum of the external truncated
polynomial algebra. The equivalence uses the full set of degree-`order + 1` words, and is
natural under precomposition in the generalized-element stage. -/
@[no_expose]
def truncatedPolynomialRepresentableBy :
    (presheaf scalars (TruncatedPolynomial k order n)).RepresentableBy
      (higherInfinitesimalsTuple R order n) where
  homEquiv {T} := by
    letI := PolynomialLocus.scalarAlgebra R scalars T
    exact (higherInfinitesimalsTuple.homEquiv R order n T).trans (wordPointEquiv order n)
  homEquiv_comp {S T} q z := by
    let := PolynomialLocus.scalarAlgebra R scalars S
    let := PolynomialLocus.scalarAlgebra R scalars T
    apply algHom_ext_X
    intro i
    change wordPointEquiv order n (higherInfinitesimalsTuple.homEquiv R order n S (q ≫ z))
        (truncatedPolynomialX k order n i) =
      q ≫ wordPointEquiv order n (higherInfinitesimalsTuple.homEquiv R order n T z)
        (truncatedPolynomialX k order n i)
    simp only [wordPointEquiv_apply_X, higherInfinitesimalsTuple.homEquiv_comp]

/-- The algebra point classified by the locus sends the variable residue to the actual
locus coordinate. -/
@[simp]
theorem truncatedPolynomial_homEquiv_X {T : C} (z : T ⟶ higherInfinitesimalsTuple R order n)
    (i : Fin n) :
    ((truncatedPolynomialRepresentableBy scalars order n).homEquiv z :
      PointHom scalars (TruncatedPolynomial k order n) T) (truncatedPolynomialX k order n i) =
        z ≫ higherInfinitesimalsTuple.coord R order n i := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  exact wordPointEquiv_apply_X order n (higherInfinitesimalsTuple.homEquiv R order n T z) i

/-- Under the inverse representation the actual locus coordinate is the image of the
variable residue under the given algebra point. -/
@[reassoc (attr := simp)]
theorem truncatedPolynomial_homEquiv_symm_coord {T : C}
    (f : PointHom scalars (TruncatedPolynomial k order n) T) (i : Fin n) :
    (truncatedPolynomialRepresentableBy scalars order n).homEquiv.symm f ≫
      higherInfinitesimalsTuple.coord R order n i = f (truncatedPolynomialX k order n i) := by
  rw [← truncatedPolynomial_homEquiv_X scalars, Equiv.apply_symm_apply]

end CategoryTheory.WeilSpectrum
