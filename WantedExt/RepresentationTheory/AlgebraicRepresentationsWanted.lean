/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.AlgebraicRepresentations

open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

/-- For a field `k`, a finite basis `b` of `V`, and an automorphism `g`, evaluating the
determinant of `universalMatrix k n` at the entries of `LinearMap.toMatrix b b g.val`
gives a unit of `k`: this evaluation is `LinearMap.det g.val`, which is a unit because
`g` is invertible. -/
public theorem isUnit_aeval_det (k : Type) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V]
    (n : ℕ) (b : Module.Basis (Fin n) k V) (g : LinearMap.GeneralLinearGroup k V) :
    IsUnit ((MvPolynomial.aeval
      (fun ij : Fin n × Fin n => LinearMap.toMatrix b b g.val ij.1 ij.2))
      (Matrix.det (universalMatrix k n))) := by
  convert LinearMap.isUnit_det g.val g.isUnit using 1
  rw [AlgHom.map_det, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  simp [universalMatrix]

/-- Evaluate `CoordinateRing k n = k[gᵢⱼ, det(g)⁻¹]` at the automorphism `g` in the
finite basis `b` of `V`. This is the `IsLocalization.Away.liftAlgHom` lift of
`MvPolynomial.aeval` at the entries of `LinearMap.toMatrix b b g.val`. Thus the image
of `X (i, j)` under the localization's algebra map evaluates to
`LinearMap.toMatrix b b g.val i j`, and the inverse of the localized universal
determinant evaluates to `(LinearMap.det g.val)⁻¹`. -/
public def coordinateEval (k : Type) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V]
    (n : ℕ) (b : Module.Basis (Fin n) k V) (g : LinearMap.GeneralLinearGroup k V) :
    CoordinateRing k n →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom (Matrix.det (universalMatrix k n))
    (f := MvPolynomial.aeval
      (fun ij : Fin n × Fin n => LinearMap.toMatrix b b g.val ij.1 ij.2))
    (isUnit_aeval_det k V n b g)

/-- For every pair `i, j` of basis indices, `coordinateEval` at the automorphism `g`
sends the image of the polynomial generator `X (i, j)` in `CoordinateRing k n` to
the `(i, j)` entry of the matrix of `g` in the finite basis `b` of `V`. -/
public theorem coordinateEval_X (k : Type) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V]
    (n : ℕ) (b : Module.Basis (Fin n) k V) (g : LinearMap.GeneralLinearGroup k V)
    (i j : Fin n) :
    coordinateEval k V n b g
      (algebraMap (MvPolynomial (Fin n × Fin n) k) (CoordinateRing k n)
        (MvPolynomial.X (i, j))) = LinearMap.toMatrix b b g.val i j := by
  simp [coordinateEval, IsLocalization.Away.liftAlgHom_apply]

/-- **Algebraic representations of the general linear group.** For an algebraically closed
field `k` of characteristic zero and finite-dimensional `k`-vector spaces `V` and `W`, construct
the predicate on representations of `GL(V)` on `W` characterized by regular matrix coefficients.
With respect to the chosen finite bases, each coefficient must be the evaluation of one fixed
element of `k[gᵢⱼ, det(g)⁻¹]` at every input automorphism `g`.

The input coordinates are those of `g` acting on `V`; the coefficients are those of its action
on `W`. Determinant localization permits expressions in entries of both `g` and `g⁻¹`, since
inverse entries are adjugate entries divided by the determinant.

Source: P. Etingof et al., *Introduction to Representation Theory*, §5.23, Definition 5.23.1,
p. 133, authors' book copy, https://math.mit.edu/~etingof/reprbook.pdf. -/
public def_wanted algebraicRepresentationPredicate (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (W : Type*) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (n m : ℕ) (bV : Module.Basis (Fin n) k V) (bW : Module.Basis (Fin m) k W) :
    { isAlgebraic : Representation k (LinearMap.GeneralLinearGroup k V) W → Prop //
      ∀ ρ : Representation k (LinearMap.GeneralLinearGroup k V) W,
        isAlgebraic ρ ↔
          ∃ c : Fin m → Fin m → CoordinateRing k n,
            ∀ (g : LinearMap.GeneralLinearGroup k V) (i j : Fin m),
              coordinateEval k V n bV g (c i j) =
                LinearMap.toMatrix bW bW (ρ g) i j }

end WantedExt.RepresentationTheory.AlgebraicRepresentations
