/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraMvPolynomial

/-!
# Multivariate polynomial substitution and reduction

Under the reduction equivalences for polynomial algebras, allowing the coefficient map
`f : A →ₐ[R] B`, the reduction of substitution is substitution along the reduced coefficient
map, with each substituted polynomial reduced coefficientwise. The two algebra-map paths
agree on the actual nilradical quotients, not only on polynomial representatives.
-/

@[expose] public section

open CategoryTheory

namespace CommAlgCat

universe u v w

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{v} R} {σ τ : Type w}

local notation "q[" V "]" => Ideal.Quotient.mkₐ R (nilradical V)
local notation "inc[" T "," V "]" => IsScalarTower.toAlgHom R V (MvPolynomial T V)
local notation "incRed[" T "," V "]" =>
  IsScalarTower.toAlgHom R (V ⧸ nilradical V) (MvPolynomial T (V ⧸ nilradical V))

/-- The reduction of native substitution along an algebra map, transported through the
polynomial reduction equivalences, is native substitution along its reduction. For each
variable, its replacement is the coefficientwise image of the original replacement. -/
theorem reductionMvPolynomialEquiv_aevalTower (f : A ⟶ B) (s : σ → MvPolynomial τ B) :
    let original := MvPolynomial.aevalTower (inc[τ,B].comp f.hom) s
    let reduced := MvPolynomial.aevalTower (incRed[τ,B].comp (reductionMap f).hom)
      (fun i ↦ MvPolynomial.mapAlgHom q[B] (s i))
    (reductionMvPolynomialEquiv τ B).toAlgHom.comp (reductionMap (ofHom original)).hom =
      reduced.comp (reductionMvPolynomialEquiv σ A).toAlgHom := by
  dsimp only
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map q[B].toRingHom
        (MvPolynomial.aevalTower (inc[τ,B].comp f.hom) s (MvPolynomial.C a)) =
      MvPolynomial.aevalTower (incRed[τ,B].comp (reductionMap f).hom)
        (fun i ↦ MvPolynomial.mapAlgHom q[B] (s i))
        (MvPolynomial.map q[A].toRingHom (MvPolynomial.C a))
    rw [MvPolynomial.aevalTower_C, MvPolynomial.map_C, MvPolynomial.aevalTower_C]
    change MvPolynomial.map q[B].toRingHom (MvPolynomial.C (f a)) =
      (MvPolynomial.C (σ := τ)) (reductionMap f (q[A] a))
    rw [MvPolynomial.map_C]
    rfl
  · intro i
    change MvPolynomial.map q[B].toRingHom
        (MvPolynomial.aevalTower (inc[τ,B].comp f.hom) s (MvPolynomial.X i)) =
      MvPolynomial.aevalTower (incRed[τ,B].comp (reductionMap f).hom)
        (fun i ↦ MvPolynomial.mapAlgHom q[B] (s i))
        (MvPolynomial.map q[A].toRingHom (MvPolynomial.X i))
    rw [MvPolynomial.aevalTower_X, MvPolynomial.map_X, MvPolynomial.aevalTower_X]
    rfl

end CommAlgCat
