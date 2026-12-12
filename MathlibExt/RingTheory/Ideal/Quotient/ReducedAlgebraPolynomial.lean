/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.Quotient
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction of polynomial algebras

For a commutative `R`-algebra `A`, reduction of `A[X]` is isomorphic over `R` to
`A_red[X]`. The map is the descent of the coefficientwise quotient map. Its inverse takes
a coefficientwise image of a polynomial to that polynomial's nilradical class. The
comparison is natural under algebra maps of the coefficient algebras.
-/

@[expose] public section

noncomputable section

open CategoryTheory Polynomial

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R]

/-- The polynomial algebra functor sends an algebra map to its coefficientwise polynomial map. -/
def polynomialAlgFunctor (R : Type u) [CommRing R] : CommAlgCat.{v} R ⥤ CommAlgCat.{v} R where
  obj A := of R (Polynomial A)
  map f := ofHom (Polynomial.mapAlgHom f.hom)
  map_id A := hom_ext (Polynomial.mapAlgHom_id (R := R) (A := A))
  map_comp f g := hom_ext ((Polynomial.mapAlgHom_comp _ g.hom f.hom).symm)

variable (A : CommAlgCat.{v} R)

local notation "Red" => reductionFunctor R
local notation "Poly" => polynomialAlgFunctor R
local notation "P" => Functor.obj Poly A
local notation "Q" => (Functor.obj Poly (Functor.obj Red A) : CommAlgCat R)
local notation "red[" X "]" => (Functor.obj Red X : CommAlgCat R)
local notation "q[" X "]" => NatTrans.app (reductionUnit R) X

/-- Every nilpotent polynomial over the reduced algebra has zero coefficients. -/
theorem isReduced_polynomial_reduction : IsReduced (Polynomial (red[A] : CommAlgCat R)) := by
  change IsReduced (Polynomial (A ⧸ nilradical A))
  have : IsReduced (A ⧸ nilradical A) := isReduced_reduction A
  refine ⟨fun p hp ↦ AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)⟩
  change p.coeff n = (0 : Polynomial (A ⧸ nilradical A)).coeff n
  rw [coeff_zero]
  exact IsReduced.eq_zero _ (Polynomial.isNilpotent_iff.mp hp n)

/-- The coefficientwise quotient map descends from the actual reduction of `A[X]` to
`A_red[X]`. -/
def reductionPolynomialMap : red[P] ⟶ Q := by
  letI : IsReduced Q := isReduced_polynomial_reduction A
  exact reductionLift ((Poly).map q[A])

/-- On the class of a polynomial, the descended map reduces each coefficient. -/
@[simp]
theorem reductionPolynomialMap_mk (p : Polynomial A) :
    reductionPolynomialMap A (q[P] p) = Polynomial.mapAlgHom q[A].hom p := rfl

/-- The coefficient of index `n` in the image is the quotient class of the original coefficient. -/
@[simp]
theorem reductionPolynomialMap_coeff (p : Polynomial A) (n : ℕ) :
    (reductionPolynomialMap A (q[P] p)).coeff n = q[A] (p.coeff n) :=
  Polynomial.coeff_mapAlgHom_apply q[A].hom p n

/-- The nilradical of `A[X]` is the extension of the nilradical of `A` along the
constant-polynomial inclusion. -/
theorem nilradical_polynomial_eq :
    nilradical (Polynomial A) = Ideal.map Polynomial.C (nilradical A) := by
  ext p
  rw [mem_nilradical, Polynomial.isNilpotent_iff, Ideal.mem_map_C_iff]
  rfl

/-- Reduction of a polynomial algebra is isomorphic to the polynomial algebra of its
coefficient reduction. Its forward map is the descended coefficientwise quotient map. -/
def reductionPolynomialEquiv : red[P] ≃ₐ[R] Q := by
  let e : red[P] ≃+* Q :=
    (Ideal.quotientEquivAlgOfEq R (nilradical_polynomial_eq A)).toRingEquiv.trans
      (Ideal.polynomialQuotientEquivQuotientPolynomial (nilradical A)).symm
  refine AlgEquiv.ofBijective (reductionPolynomialMap A).hom ?_
  have he (x : red[P]) : reductionPolynomialMap A x = e x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Polynomial.map (Ideal.Quotient.mk (nilradical A)) p =
      (Ideal.polynomialQuotientEquivQuotientPolynomial (nilradical A)).symm
        (Ideal.Quotient.mk (Ideal.map Polynomial.C (nilradical A)) p)
    exact (Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk (nilradical A) p).symm
  exact (funext he).symm ▸ e.bijective

/-- The equivalence has the descended map as its underlying algebra homomorphism. -/
theorem reductionPolynomialEquiv_toAlgHom :
    (reductionPolynomialEquiv A).toAlgHom = (reductionPolynomialMap A).hom := rfl

/-- The image of a monomial class is the monomial with its coefficient reduced. -/
@[simp]
theorem reductionPolynomialEquiv_monomial (n : ℕ) (a : A) :
    reductionPolynomialEquiv A (q[P] (monomial n a)) = monomial n (q[A] a) :=
  Polynomial.mapAlgHom_monomial q[A].hom n a

/-- The inverse sends the coefficientwise image of a polynomial to its original class. -/
@[simp]
theorem reductionPolynomialEquiv_symm_map (p : Polynomial A) :
    (reductionPolynomialEquiv A).symm (Polynomial.mapAlgHom q[A].hom p) = q[P] p :=
  (reductionPolynomialEquiv A).symm_apply_apply (q[P] p)

/-- Reducing polynomial algebras and forming polynomials after reduction give naturally
isomorphic functors, via the descended coefficientwise quotient maps. -/
def reductionPolynomialNatIso :
    polynomialAlgFunctor.{u, v} R ⋙ reductionFunctor R ≅
      reductionFunctor R ⋙ polynomialAlgFunctor.{u, v} R :=
  NatIso.ofComponents (fun A ↦ isoMk (reductionPolynomialEquiv A)) (fun {A B} f ↦ by
    apply (cancel_epi q[Functor.obj Poly A]).mp
    apply hom_ext
    apply AlgHom.ext
    intro p
    change ((Polynomial.mapAlgHom q[B].hom).comp (Polynomial.mapAlgHom f.hom)) p =
      ((Polynomial.mapAlgHom ((Red).map f).hom).comp (Polynomial.mapAlgHom q[A].hom)) p
    have h : q[B].hom.comp f.hom = ((Red).map f).hom.comp q[A].hom :=
      congrArg CommAlgCat.Hom.hom ((reductionUnit R).naturality f)
    rw [Polynomial.mapAlgHom_comp, Polynomial.mapAlgHom_comp, h])

end CommAlgCat
