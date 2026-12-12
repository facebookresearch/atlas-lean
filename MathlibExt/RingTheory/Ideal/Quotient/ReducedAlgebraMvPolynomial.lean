/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Reduction of multivariate polynomial algebras

Reduction of `MvPolynomial σ A` is isomorphic over the base to `MvPolynomial σ A_red`.
The forward map descends the coefficientwise quotient map. The inverse takes a polynomial
of residue classes to the class of a lift, which is independent of the lift because a
polynomial with nilpotent coefficients is nilpotent. The variable type need not be finite.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CommAlgCat

universe u v w

variable {R : Type u} [CommRing R] (σ : Type w) (A : CommAlgCat.{v} R)

local notation "red[" B "]" => (Functor.obj (reductionFunctor R) B : CommAlgCat R)
local notation "P" => CommAlgCat.of R (MvPolynomial σ A)
local notation "Q" => CommAlgCat.of R (MvPolynomial σ (A ⧸ nilradical A))
local notation "q[" B "]" => NatTrans.app (reductionUnit R) B

/-- The coefficientwise quotient map on polynomials descends to the nilradical quotient. -/
def reductionMvPolynomialMap : red[P] ⟶ Q := by
  letI : IsReduced (A ⧸ nilradical A) := isReduced_reduction A
  letI : IsReduced Q := show IsReduced (MvPolynomial σ (A ⧸ nilradical A)) from inferInstance
  exact reductionLift (ofHom (MvPolynomial.mapAlgHom q[A].hom))

/-- On a polynomial representative, the descended map is the native coefficient map. -/
@[simp]
theorem reductionMvPolynomialMap_mk (p : MvPolynomial σ A) :
    reductionMvPolynomialMap σ A (q[P] p) = MvPolynomial.mapAlgHom q[A].hom p := rfl

/-- Each coefficient is sent to its residue class in the coefficient algebra. -/
@[simp]
theorem reductionMvPolynomialMap_coeff (p : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (reductionMvPolynomialMap σ A (q[P] p)).coeff d = q[A] (p.coeff d) :=
  MvPolynomial.coeff_map q[A].hom.toRingHom p d

/-- The comparison between the reduction of `MvPolynomial σ A` and polynomials over the
reduction of `A` is an algebra equivalence. -/
def reductionMvPolynomialEquiv : red[P] ≃ₐ[R] Q := by
  refine AlgEquiv.ofBijective (reductionMvPolynomialMap σ A).hom ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.mpr (mem_nilradical.mpr (MvPolynomial.isNilpotent_iff.mpr ?_))
    intro d
    rw [MvPolynomial.coeff_sub]
    have hd := congrArg (fun f : MvPolynomial σ (A ⧸ nilradical A) ↦ f.coeff d) h
    change (reductionMvPolynomialMap σ A (q[P] p)).coeff d =
      (reductionMvPolynomialMap σ A (q[P] p')).coeff d at hd
    rw [reductionMvPolynomialMap_coeff, reductionMvPolynomialMap_coeff] at hd
    exact mem_nilradical.mp (Ideal.Quotient.eq.mp hd)
  · intro y
    have hmap := MvPolynomial.map_surjective (σ := σ) (Ideal.Quotient.mk (nilradical A))
      Ideal.Quotient.mk_surjective
    obtain ⟨p, hp⟩ := hmap y
    exact ⟨q[P] p, hp⟩

/-- The equivalence has the quotient descent of the native polynomial map as its forward map. -/
theorem reductionMvPolynomialEquiv_toAlgHom :
    (reductionMvPolynomialEquiv σ A).toAlgHom = (reductionMvPolynomialMap σ A).hom := rfl

/-- The forward equivalence reduces the coefficient at each exponent tuple. -/
@[simp]
theorem reductionMvPolynomialEquiv_coeff (p : MvPolynomial σ A) (d : σ →₀ ℕ) :
    (reductionMvPolynomialEquiv σ A (q[P] p)).coeff d = q[A] (p.coeff d) :=
  reductionMvPolynomialMap_coeff σ A p d

/-- The class of a monomial maps to the monomial at the same exponent with reduced coefficient. -/
@[simp]
theorem reductionMvPolynomialEquiv_monomial (d : σ →₀ ℕ) (a : A) :
    reductionMvPolynomialEquiv σ A (q[P] (MvPolynomial.monomial d a)) =
      MvPolynomial.monomial d (q[A] a) :=
  MvPolynomial.map_monomial q[A].hom.toRingHom d a

/-- The inverse sends the coefficientwise image of any lift to the class of that lift. -/
@[simp]
theorem reductionMvPolynomialEquiv_symm_map (p : MvPolynomial σ A) :
    (reductionMvPolynomialEquiv σ A).symm (MvPolynomial.mapAlgHom q[A].hom p) = q[P] p :=
  (reductionMvPolynomialEquiv σ A).symm_apply_apply (q[P] p)

/-- The inverse sends a residue monomial to the class of the same monomial with a lifted
coefficient. -/
@[simp]
theorem reductionMvPolynomialEquiv_symm_monomial (d : σ →₀ ℕ) (a : A) :
    (reductionMvPolynomialEquiv σ A).symm (MvPolynomial.monomial d (q[A] a)) =
      q[P] (MvPolynomial.monomial d a) :=
  (reductionMvPolynomialEquiv σ A).symm_apply_eq.mpr
    (reductionMvPolynomialEquiv_monomial σ A d a).symm

end CommAlgCat
