/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Matrix.TraceEigenvalues
public import MathlibExt.Geometry.Euclidean.IsometryLinear
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
public import MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalization
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

namespace MathlibExt.Geometry.EuclideanCongruenceQuadraticEquationsWanted

open scoped RealInnerProductSpace
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

/-- The real quadratic polynomial `⟪A x, x⟫ + 2 * ⟪b, x⟫ + c` on Euclidean space. -/
noncomputable def quadraticPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadForm A (WithLp.ofLp x) + 2 * ⟪b, x⟫ + c

/-- The predicate `Aa = −b`; for symmetric `A`, this says that `a` is a centre of the quadratic
polynomial. -/
def IsCentre {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b a : EuclideanSpace ℝ (Fin n)) : Prop :=
  Matrix.toEuclideanLin A a = -b

/-- The orthogonal projection of the linear coefficient onto the kernel of `A`. -/
noncomputable def kernelComponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  let K := LinearMap.ker (Matrix.toEuclideanLin A)
  letI := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact K.starProjection b

/-- Equation congruence allows a Euclidean motion and a nonzero equation multiplier. -/
def EquationsCongruent {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ t : EuclideanSpace ℝ (Fin n), ∀ x : EuclideanSpace ℝ (Fin n),
      g x = r * f (U x + t)

/-- **Euclidean congruence of quadratic equations.** In dimension `n ≥ 1`, let
`f(x) = ⟪A x, x⟫ + 2 * ⟪b, x⟫ + c` and `g(x) = ⟪B x, x⟫ + 2 * ⟪d, x⟫ + e`, with real,
symmetric, nonzero quadratic matrices. Write `u`, `v` for the respective projections of the
linear coefficients onto the kernels. Each polynomial has a centre exactly when its projection
vanishes, and its value is independent of the centre chosen.

The equations are congruent exactly in one of these three cases: both have centres of nonzero
value and their spectra divided by those values agree; both have centres of zero value and
their spectra agree after one common nonzero real scaling; or neither has a centre and their
spectra divided by `‖u‖`, `‖v‖` agree up to one common sign. Spectral agreement is expressed by a
permutation of all `n` eigenvalues, including zeros and multiplicities. Orthogonal maps may
reverse orientation; the space is not dilated. The equation multiplier may have either sign.

Sources: Batildo Requejo Fernández, *Geometría*, chapter X, Lemma 1.4 and §§2.1, 2.4, 2.6,
https://matematicas.unex.es/~brequejo/GEOMETRIA%20PROYECTIVA%2C%20AFIN%20Y%20EUCLIDEA/CAPITULO%2010.pdf#page=10;
Frédéric Paulin, *Cours d'agrégation : algèbre et géométrie euclidienne et hermitienne*,
Definition 3.11, p. 99, and Theorem 3.15, pp. 108–109,
https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=108.
Requejo's nonzero-centre row normalizes the centre value to `-1`, giving `-A/c₀`; his
no-centre row uses a linear coefficient of magnitude one, giving half our normalized
quadratic coefficients, up to the same common sign. -/
public theorem_wanted euclidean_congruence_quadratic_equations
    (n : ℕ) (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (b d : EuclideanSpace ℝ (Fin n)) (c e : ℝ) :
    let f := quadraticPolynomial A b c
    let g := quadraticPolynomial B d e
    let u := kernelComponent A b
    let v := kernelComponent B d
    let α := (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues
    let β := (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues
    ((∃ a : EuclideanSpace ℝ (Fin n), IsCentre A b a) ↔ u = 0) ∧
    ((∃ a : EuclideanSpace ℝ (Fin n), IsCentre B d a) ↔ v = 0) ∧
    (∀ a a' : EuclideanSpace ℝ (Fin n), IsCentre A b a → IsCentre A b a' →
      f a = f a') ∧
    (∀ a a' : EuclideanSpace ℝ (Fin n), IsCentre B d a → IsCentre B d a' →
      g a = g a') ∧
    (EquationsCongruent f g ↔
      (∃ a a' : EuclideanSpace ℝ (Fin n),
        IsCentre A b a ∧ IsCentre B d a' ∧ f a ≠ 0 ∧ g a' ≠ 0 ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, α i / f a = β (σ i) / g a') ∨
      (∃ a a' : EuclideanSpace ℝ (Fin n),
        IsCentre A b a ∧ IsCentre B d a' ∧ f a = 0 ∧ g a' = 0 ∧
        ∃ r : ℝ, r ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
          r * α i = β (σ i)) ∨
      (u ≠ 0 ∧ v ≠ 0 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n,
          ε * (α i / ‖u‖) = β (σ i) / ‖v‖))

end MathlibExt.Geometry.EuclideanCongruenceQuadraticEquationsWanted
