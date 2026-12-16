/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Geometry.Polytope.Faces

/-!
# Complexity of common Lyapunov certificates

A common Lyapunov certificate for a family `A : ι → Matrix (Fin n) (Fin n) ℝ` is a function
`V : (Fin n → ℝ) → ℝ` that vanishes at `0`, is positive away from `0`, and decreases strictly along
every matrix of the family: `V (A i *ᵥ x) < V x` for every `i` and every `x ≠ 0`. Theorem 1 of
Ahmadi and Jungers concerns four classes of such certificates, each with its own complexity: the
degree of a homogeneous polynomial, the number of facets of the unit sublevel set of a maximum of
absolute values of linear forms, and the number of positive definite quadratic forms of which the
certificate is the pointwise maximum or minimum.

## Main definitions

* `Matrix.LyapunovCertificateClass`: labels for the four classes.
* `Matrix.IsCommonLyapunovCertificate`: `V` is a common Lyapunov certificate for `A` in a given
  class, of complexity at most `d`.

## References

* [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched
  linear systems* (§1, pp. 2–5)][ahmadi2016lyapunov]
-/

@[expose] public section

open MathlibExt.Geometry.Polytope

namespace Matrix

/-- **Classes of common Lyapunov certificates.** Labels for the four classes of candidate Lyapunov
functions in Theorem 1 of Ahmadi and Jungers: homogeneous polynomials, polytopic functions, maxima
of quadratic forms and minima of quadratic forms. The type only names the classes;
`IsCommonLyapunovCertificate` defines membership in each class and its complexity parameter.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems* (§1, pp. 3–4, and Theorem 1, p. 5)][ahmadi2016lyapunov]. -/
inductive LyapunovCertificateClass where
  /-- Names the class of homogeneous polynomials of positive even degree, whose complexity is the
  degree. -/
  | polynomial
  /-- Names the class of maxima of the absolute values of finitely many linear forms whose
  coefficient vectors span the space, whose complexity is the number of facets of the polytope
  where the function is at most `1`. -/
  | polytopic
  /-- Names the class of pointwise maxima of finitely many positive definite quadratic forms, whose
  complexity is the number of forms. -/
  | maxOfQuadratics
  /-- Names the class of pointwise minima of finitely many positive definite quadratic forms, whose
  complexity is the number of forms. -/
  | minOfQuadratics

variable {ι : Type*} {n : ℕ}

/-- **Common Lyapunov certificate of bounded complexity.** Let $(A_i)_{i \in \iota}$ be a family of
real $n \times n$ matrices, let $\mathcal C$ be one of the four certificate classes and let $d$ be
a natural number. A function $V : \mathbb R^n \to \mathbb R$ is a common Lyapunov certificate for
the family in the class $\mathcal C$ of complexity at most $d$ if $V(0) = 0$, $V(x) > 0$ for every
$x \ne 0$,

$$V(A_i x) < V(x) \qquad (i \in \iota,\ x \ne 0),$$

and $V$ lies in $\mathcal C$ with complexity at most $d$:

* polynomial: $V(x) = p(x)$ for all $x$, for a real polynomial $p$ in $n$ variables that is
  homogeneous of an even degree $k$ with $1 \le k \le d$;
* polytopic: $V(x) = \max_{1 \le j \le s} |c_j^{\mathsf T} x|$ for all $x$, for vectors
  $c_1, \ldots, c_s$ that span $\mathbb R^n$ (their number $s$ is not bounded), and the set
  $\{x : V(x) \le 1\}$ is the convex hull of a finite set $t$ and has at most $d$ facets:
  `faceNumber t (dim t - 1) ≤ d`, the number of nonempty faces of $\operatorname{conv} t$
  (`MathlibExt.Geometry.Polytope.faces`) whose affine hull has dimension
  $\dim(\operatorname{conv} t) - 1$, with truncated subtraction;
* maximum of quadratics: $V(x) = \max_{1 \le j \le s} x^{\mathsf T} P_j x$ for all $x$, for real
  symmetric positive definite matrices $P_1, \ldots, P_s$ with $1 \le s \le d$;
* minimum of quadratics: $V(x) = \min_{1 \le j \le s} x^{\mathsf T} P_j x$ for all $x$, for real
  symmetric positive definite matrices $P_1, \ldots, P_s$ with $1 \le s \le d$.

The decrease is required for every matrix of the family. The page takes a finite nonempty family
and $n \ge 1$; the definition allows any index type and any $n$. In the polytopic class, $s = 0$
gives the maximum $0$ (the supremum of the empty family in `ℝ`), and an empty family of vectors
spans $\mathbb R^n$ only for $n = 0$.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems* (§1, pp. 2–4, and Theorem 1, p. 5)][ahmadi2016lyapunov]. -/
def IsCommonLyapunovCertificate (A : ι → Matrix (Fin n) (Fin n) ℝ) (C : LyapunovCertificateClass)
    (d : ℕ) (V : (Fin n → ℝ) → ℝ) : Prop :=
  (match C with
    | .polynomial => ∃ (p : MvPolynomial (Fin n) ℝ) (k : ℕ),
        p.IsHomogeneous k ∧ 0 < k ∧ Even k ∧ k ≤ d ∧ ∀ x, V x = MvPolynomial.eval x p
    | .polytopic => ∃ (s : ℕ) (c : Fin s → Fin n → ℝ),
        Submodule.span ℝ (Set.range c) = ⊤ ∧ (∀ x, V x = ⨆ j, |c j ⬝ᵥ x|) ∧
          ∃ t : Finset (Fin n → ℝ), convexHull ℝ (t : Set (Fin n → ℝ)) = {x | V x ≤ 1} ∧
            faceNumber t (dim t - 1) ≤ d
    | .maxOfQuadratics => ∃ (s : ℕ) (P : Fin s → Matrix (Fin n) (Fin n) ℝ),
        0 < s ∧ s ≤ d ∧ (∀ j, (P j).PosDef) ∧ ∀ x, V x = ⨆ j, x ⬝ᵥ (P j *ᵥ x)
    | .minOfQuadratics => ∃ (s : ℕ) (P : Fin s → Matrix (Fin n) (Fin n) ℝ),
        0 < s ∧ s ≤ d ∧ (∀ j, (P j).PosDef) ∧ ∀ x, V x = ⨅ j, x ⬝ᵥ (P j *ᵥ x)) ∧
  V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧ ∀ i, ∀ x, x ≠ 0 → V (A i *ᵥ x) < V x

end Matrix
