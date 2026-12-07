/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Smoothness of a plane curve where a partial derivative is a unit

Let `A` be a commutative ring, `f ∈ A[x, y]` (as `MvPolynomial (Fin 2) A`) and
`B = A[x, y] / (f)`. If `q` is a prime of `B` not containing the image of a partial derivative
`∂f/∂x_i`, then `B` is smooth over `A` at `q`
(`MvPolynomial.isSmoothAt_planeCurve_of_pderiv_notMem`).

The proof localizes at the image `g` of `∂f/∂x_i`: the presentation of `B` with the single
relation `f`, composed with the presentation of the localization `B[1/g]`, is submersive, since
its Jacobian is `g²`, a unit of `B[1/g]`. So `B[1/g]` is standard smooth over `A`, and the
localization of `B` at `q` is a further localization of `B[1/g]`.
-/

@[expose] public section

namespace MvPolynomial

variable {A : Type*} [CommRing A]

/-- The localization of `A[x, y] / (v ())` away from the image of a partial derivative of
`v ()` is formally smooth over `A`; stated for the ideal spanned by the range of
`v : Unit → A[x, y]`, the form `Algebra.PreSubmersivePresentation.naive` takes. -/
private lemma formallySmooth_localizationAway_pderiv (v : Unit → MvPolynomial (Fin 2) A)
    (i : Fin 2) :
    Algebra.FormallySmooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range v)) (pderiv i (v ())))) := by
  set S := MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range v)
  set g : S := Ideal.Quotient.mk (Ideal.span (Set.range v)) (pderiv i (v ()))
  let P : Algebra.PreSubmersivePresentation A S (Fin 2) Unit :=
    Algebra.PreSubmersivePresentation.naive (fun _ => i) (fun _ _ _ => rfl)
  let Q : Algebra.PreSubmersivePresentation S (Localization.Away g) Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway (Localization.Away g) g
  have hP : P.jacobian = g := by
    have hmk : (aeval fun j => Ideal.Quotient.mk (Ideal.span (Set.range v)) (X j)) =
        Ideal.Quotient.mkₐ A (Ideal.span (Set.range v)) :=
      algHom_ext fun j => by simp
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
      Algebra.Generators.algebraMap_apply]
    erw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    exact DFunLike.congr_fun hmk _
  have hunit : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, hP, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit g).mul (IsLocalization.Away.algebraMap_isUnit g)
  have := (⟨Q.comp P, hunit⟩ :
    Algebra.SubmersivePresentation A (Localization.Away g) _ _).isStandardSmooth
  have hsm : Algebra.Smooth A (Localization.Away g) := inferInstance
  exact hsm.formallySmooth

/-- **A plane curve is smooth where a partial derivative is a unit.** Let `A` be a commutative ring,
`f ∈ A[x, y]` and `B = A[x, y] / (f)`, with `x = X 0` and `y = X 1`. If `q` is a prime of `B` that
does not contain the image of the partial derivative `∂f/∂x_i` (`MvPolynomial.pderiv i f`) for
some `i`, then `B` is smooth over `A` at `q`. With `i = 1` this is: `A → B` is smooth at `q` if
`f_y ∉ q`; with `i = 0`, if `f_x ∉ q`.

This is the "if" direction of the Jacobian criterion, The Stacks Project, Lemma 10.137.15
(Tag 00TE), for one equation in two variables, but without that lemma's hypothesis that `B` is a
relative global complete intersection. With `g` the image of `∂f/∂x_i`,
`B[1/g] = A[x, y, t]/(f, t g - 1)` is standard smooth (Definition 10.137.5, Tag 00T6): the
determinant of the partial derivatives of `f` and `t g - 1` with respect to `x_i` and `t` is `g²`,
a unit. So `B[1/g]` is smooth over `A` (Lemma 10.137.6 (1), Tag 00T7), and as `g ∉ q`, `A → B` is
smooth at `q` in the sense of Definition 10.137.10 (Tag 00TB). The differentials of `B` are
described by `MvPolynomial.kaehlerDifferential_planeCurve`.

Source: The Stacks Project, read on its website on 30 November 2026, whose source repository
<https://github.com/stacks/stacks-project> was then at commit
`a04446e57ec1fbc252a871afcec7752fb2807b14` (28 July 2026): Lemma 10.137.15 (Tag 00TE),
Definition 10.137.5 (Tag 00T6), Lemma 10.137.6 (Tag 00T7) and Definition 10.137.10 (Tag 00TB). -/
theorem isSmoothAt_planeCurve_of_pderiv_notMem (f : MvPolynomial (Fin 2) A)
    (i : Fin 2) (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime]
    (hq : Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f) ∉ q) :
    Algebra.IsSmoothAt A q := by
  have hrange : Set.range (fun _ : Unit => f) = {f} := Set.range_const
  revert q
  rw [← hrange]
  intro q _ hq
  set S := MvPolynomial (Fin 2) A ⧸ Ideal.span (Set.range fun _ : Unit => f)
  set g : S := Ideal.Quotient.mk _ (pderiv i f)
  have := formallySmooth_localizationAway_pderiv (fun _ : Unit => f) i
  have hle : Submonoid.powers g ≤ q.primeCompl :=
    (Submonoid.powers_le (P := q.primeCompl)).mpr hq
  let _ : Algebra (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers g) q.primeCompl hle
  have : IsScalarTower S (Localization.Away g) (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away g)
    (Localization.AtPrime q) (Submonoid.powers g) q.primeCompl hle
  have : Algebra.FormallySmooth (Localization.Away g) (Localization.AtPrime q) :=
    Algebra.FormallySmooth.of_isLocalization
      (Submonoid.map (algebraMap S (Localization.Away g)) q.primeCompl)
  have : IsScalarTower A (Localization.Away g) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A S (Localization.Away g),
        ← IsScalarTower.algebraMap_apply S (Localization.Away g) (Localization.AtPrime q),
        ← IsScalarTower.algebraMap_apply]
  exact Algebra.FormallySmooth.comp A (Localization.Away g) (Localization.AtPrime q)

end MvPolynomial
