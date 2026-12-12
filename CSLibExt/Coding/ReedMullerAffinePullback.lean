/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine pullbacks of Reed–Muller polynomials and evaluation tables

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Definition 13.1.2 and Proposition 13.1.3, p. 272. The book
defines affine substitution over finite fields in finitely many variables and proves that it
does not raise total degree. Here formal pullback is defined over any field with finitely many
input coordinates, and closure of Reed–Muller evaluation tables is deduced.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial Matrix

variable {F σ τ : Type*} [Field F] [Fintype σ] [DecidableEq σ]

/-- **Affine substitution.** Let $F$ be a field, $\sigma$ a finite index type, $\tau$ an index
type, and $A : F^\sigma \to F^\tau$ an $F$-affine map, written $A(x) = Mx + b$ with
$M = (M_{ij})_{i \in \tau,\, j \in \sigma}$ the matrix of its linear part and $b = A(0)$. The affine
substitution along $A$ is the $F$-algebra homomorphism from $F[X_i : i \in \tau]$ to
$F[X_j : j \in \sigma]$ that replaces each variable $X_i$, $i \in \tau$, by
$\sum_{j \in \sigma} M_{ij} X_j + b_i$. This is a substitution of formal polynomials, not an
interpolation of the composed function.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Definition 13.1.2 and Proposition 13.1.3, p. 272, for finite
fields; this substitution also applies to arbitrary fields. -/
noncomputable def affinePullback (A : (σ → F) →ᵃ[F] (τ → F)) :
    MvPolynomial τ F →ₐ[F] MvPolynomial σ F :=
  aeval fun i ↦ (∑ j, C (LinearMap.toMatrix' A.linear i j) * X j) + C (A 0 i)

/-- **Evaluation of the pullback.** Let $F$ be a field, $\sigma$ a finite index type, $\tau$ an
index type, $A : F^\sigma \to F^\tau$ an $F$-affine map and $P \in F[X_i : i \in \tau]$. For every
$x \in F^\sigma$, evaluating at $x$ the polynomial obtained from $P$ by affine substitution along
$A$ gives $P(A(x))$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Definition 13.1.2, p. 272, for the composition of a
finite-field polynomial with affine coordinate forms; evaluation compatibility is made explicit
here. -/
theorem eval_affinePullback (A : (σ → F) →ᵃ[F] (τ → F)) (P : MvPolynomial τ F) (x : σ → F) :
    eval x (affinePullback A P) = eval (A x) P := by
  change aeval x (aeval _ P) = aeval (A x) P
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  change ((LinearMap.toMatrix' A.linear) *ᵥ x) i + A 0 i = A x i
  rw [LinearMap.toMatrix'_mulVec]
  exact congrFun (congrFun A.decomp x) i |>.symm

/-- **Total degree under affine substitution.** Let $F$ be a field, $\sigma$ a finite index type,
$\tau$ an index type, $A : F^\sigma \to F^\tau$ an $F$-affine map and $P \in F[X_i : i \in \tau]$.
The polynomial $P \circ A \in F[X_j : j \in \sigma]$ obtained from $P$ by affine substitution
along $A$ satisfies $\deg(P \circ A) \leq \deg(P)$, where $\deg$ is the total degree.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.3, p. 272, for finite fields and finitely
many variables; the statement here permits any field and any index type $\tau$. -/
theorem totalDegree_affinePullback_le (A : (σ → F) →ᵃ[F] (τ → F)) (P : MvPolynomial τ F) :
    (affinePullback A P).totalDegree ≤ P.totalDegree := by
  classical
  have hcoord (i : τ) : ((affinePullback A) (X i)).totalDegree ≤ 1 := by
    rw [affinePullback, aeval_X]
    refine (totalDegree_add ..).trans (max_le (totalDegree_finsetSum_le fun j _ ↦ ?_) ?_)
    · exact (totalDegree_mul ..).trans (by simp)
    · simp
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul ..).trans ?_
  simp only [affinePullback, aeval_C, algebraMap_eq, totalDegree_C, zero_add, map_pow]
  apply (totalDegree_finsetProd ..).trans
  exact (Finset.sum_le_sum fun j _ ↦ (totalDegree_pow ..).trans
    (Nat.mul_le_mul_left _ (hcoord j))).trans (by simpa [Finsupp.sum] using le_totalDegree hd)

omit [Fintype σ] [DecidableEq σ] in
/-- **Affine restriction of a Reed–Muller codeword.** Let $F$ be a field, $\sigma$ a finite index
type, $\tau$ an index type, $d$ a natural number and $A : F^\sigma \to F^\tau$ an $F$-affine map.
If $w : F^\tau \to F$ belongs to the Reed–Muller code of order $d$, that is, $w$ is the evaluation
table of a polynomial in $F[X_i : i \in \tau]$ of total degree at most $d$, then
$w \circ A : F^\sigma \to F$ belongs to the Reed–Muller code of order $d$ on $F^\sigma$. The sizes
of $\sigma$ and $\tau$ may differ, and $A$ need not be injective.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Proposition 13.1.3, p. 272, for the degree bound over finite
fields. Closure of the evaluation code is deduced here. -/
theorem comp_affineMap_mem_code [Finite σ] {d : ℕ} {w : (τ → F) → F} (hw : w ∈ code F τ d)
    (A : (σ → F) →ᵃ[F] (τ → F)) : w ∘ A ∈ code F σ d := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨P, hP, heval⟩ := mem_code_iff.mp hw
  exact mem_code_iff.mpr ⟨affinePullback A P, (totalDegree_affinePullback_le A P).trans hP,
    fun x ↦ (eval_affinePullback A P x).trans (heval _)⟩

end Cslib.CodingTheory.ReedMuller
