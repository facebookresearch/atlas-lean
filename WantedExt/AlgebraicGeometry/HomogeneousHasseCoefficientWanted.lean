/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.Supersingular
public import MathlibExt.AlgebraicGeometry.FrobeniusGeometry
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WantedExt.AlgebraicGeometry.HomogeneousHasseCoefficient

/-- The reduced closed zero scheme of `F` in the projective plane over `k`.
For a smooth homogeneous equation this is its usual projective hypersurface. -/
def planeCurve (k : Type*) [Field k] (F : MvPolynomial (Fin 3) k) :
    Over (Spec (CommRingCat.of k)) :=
  letI := @MvPolynomial.gradedAlgebra
  let P := MathlibExt.AlgebraicGeometry.ProjectiveSpace.projectiveSpace k 2
  let Z : TopologicalSpace.Closeds P.left :=
    ⟨ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 3) k) {F},
      ProjectiveSpectrum.isClosed_zeroLocus _ _⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  Over.mk (I.subschemeι ≫ P.hom)

/-- **The homogeneous Hasse coefficient of a smooth plane cubic.** Let `p ≥ 5` be prime and
let `F(w,x,y)` be a nonzero homogeneous cubic over an algebraic closure of `ZMod p`.
The hypothesis `hSmooth` is the projective Jacobian criterion: at each nonzero zero of `F`,
at least one partial derivative is nonzero. For any elliptic Weierstrass model `W` and any
isomorphism `e` over the field from this cubic to the projective curve of `W`, the elliptic
curve is supersingular if and only if the coefficient of `(wxy)^(p-1)` in `F^(p-1)` is zero.
The chosen origin is the inverse image under `e` of the Weierstrass origin `[0:1:0]`.
Quantifying over all such `W` and `e` covers every chosen origin; the criterion depends only
on the vanishing of the coefficient, so that vanishing is intrinsic despite the dependence
of the scalar on the equation and coordinates.

Sources: Keenan Monks, *On supersingular elliptic curves and hypergeometric functions*,
Involve 5 (2012), Definition 2.1 and Lemma 2.2, pp. 102–103;
Momonari Kudo and Shushi Harashita, *Superspecial curves of genus 4 in small characteristic*,
Finite Fields and Their Applications 45 (2017), §1 and Proposition B.2.2,
https://arxiv.org/abs/1607.01114. -/
theorem_wanted isSupersingular_iff_coeff_eq_zero
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (F : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)))
    (hF : F.IsHomogeneous 3) (hF_ne : F ≠ 0)
    (hSmooth : ∀ v : Fin 3 → AlgebraicClosure (ZMod p), v ≠ 0 →
      MvPolynomial.eval v F = 0 →
      ∃ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i F) ≠ 0)
    (W : WeierstrassCurve.Affine (AlgebraicClosure (ZMod p))) [W.IsElliptic]
    (e : planeCurve (AlgebraicClosure (ZMod p)) F ≅
      planeCurve (AlgebraicClosure (ZMod p)) W.toProjective.polynomial) :
    W.IsSupersingular ↔
      (F ^ (p - 1)).coeff
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 => p - 1)) = 0

end WantedExt.AlgebraicGeometry.HomogeneousHasseCoefficient
