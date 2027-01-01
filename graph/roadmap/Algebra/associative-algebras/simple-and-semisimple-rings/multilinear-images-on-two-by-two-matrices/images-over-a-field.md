# Values of a multilinear polynomial on two-by-two matrices

Let $K$ be a field and $m\ge 1$. In the free associative algebra $K\langle X_1,\ldots,X_m\rangle$, consider a multilinear polynomial in the sense of Malev's Definition 1:

$$
p(X_1,\ldots,X_m)=\sum_{\sigma\in S_m}a_\sigma X_{\sigma(1)}\cdots X_{\sigma(m)},\qquad a_\sigma\in K.
$$

Each word uses every variable once; its order specifies the order of matrix multiplication. Write $M_2(K)$ for the algebra of two-by-two matrices with entries in $K$. The image here is the set of values itself, not its linear span:

$$
\operatorname{Im}p=\{p(A_1,\ldots,A_m):A_1,\ldots,A_m\in M_2(K)\}.
$$

Write $K I_2=\{\lambda I_2:\lambda\in K\}$ for the scalar matrices and $\mathfrak{sl}_2(K)=\{A\in M_2(K): A_{11}+A_{22}=0\}$ for the trace-zero matrices.

**Theorem (Malev).** Over any field $K$, at least one of the following holds:

$$
\operatorname{Im}p=\{0\},\qquad
\operatorname{Im}p=K I_2,\qquad
\mathfrak{sl}_2(K)\subseteq\operatorname{Im}p.
$$

For $K=\mathbb R$ there is a stronger conclusion: the image equals one of $\{0\}$, $\mathbb R I_2$, $\mathfrak{sl}_2(\mathbb R)$ and $M_2(\mathbb R)$. The arbitrary-field assertion only gives containment in the third case.

## Depends on


- [Field](../../../rings-and-fields/field.md) specifies the coefficients, with no restriction on their characteristic; the [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) indexes the orders of the $m$ factors.
- Evaluation substitutes $A_i$ for $X_i$ in the free associative algebra (`FreeAlgebra.lift`); the [Matrix multiplication tensor](../../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-tensor.md) describes the coefficients of the matrix product used at each multiplication.
- The scalar matrices are the range of `Matrix.scalar` on two indices, and the trace used to define $\mathfrak{sl}_2(K)$ is the sum of the two diagonal entries (`Matrix.trace`).
- [Value set of a multilinear polynomial on two-by-two matrices](multilinear-matrix-value-set.md)

## Proof depends on


- Lemmas 1–2, recalled by Malev from Kanel-Belov, Malev and Rowen, restrict matrix-unit evaluations to zero, a multiple of an off-diagonal unit, or a diagonal matrix, and supply the off-diagonal units in the nonscalar case.
- Lemma 6 combines the off-diagonal plane of values with similarity to obtain each nonscalar trace-zero matrix.
- For a polynomial with a nonscalar value in characteristic two, the final step in the proof of Theorem 1 supplies the scalar matrices as well, since they too have trace zero.
- In the real case, if the image strictly contains $\mathfrak{sl}_2(\mathbb R)$, Lemmas 9–11 supply the matrices of nonzero discriminant, the nonscalar matrices of zero discriminant and the scalar matrices, respectively.
- [A two-dimensional subspace in a multilinear image](two-dimensional-multilinear-image.md)
- [Nonscalar trace-zero matrices have a zero-diagonal form](trace-zero-off-diagonal-similarity.md)
- [Generic real tuples satisfying a strict inequality](generic-real-tuples-strict-inequality.md)

## Expansion

Use the set of simultaneous evaluations in both conclusions, keeping the trace-zero containment over an arbitrary field distinct from the four image equalities over the reals.

Over an arbitrary field, establish closure of the value set under scaling and conjugation, and distinguish the zero image from a nonzero scalar-only image. In the nonscalar case, record the matrix-unit evaluation and span results (Lemmas 1–2) and the diagonal/off-diagonal restriction used in the index-swap argument (§3). Use the multilinear image lemma to obtain the full off-diagonal plane of values, then apply the similarity lemma to obtain every nonscalar trace-zero matrix (Lemma 6). For trace-zero scalars, only zero needs to be accounted for outside characteristic two; in characteristic two, establish that every scalar matrix occurs in the nonscalar case (proof of Theorem 1).

Over the reals, distinguish equality with the trace-zero space from strict containment of that space. In the strict-containment case, establish that the determinant divided by the square of the trace takes every real value on polynomial values with nonzero trace (Lemmas 7–8). Then cover matrices of nonzero discriminant, with the trace-zero cases already supplied by the field argument; nonscalar matrices of zero discriminant, including the nilpotent case and the generic-matrix and invariant-theory arguments for the nonnilpotent case; and scalar matrices (Lemmas 9–11). These steps are needed for the four real image equalities.

## Sources

- S. Malev, [*The images of non-commutative polynomials evaluated on 2 × 2 matrices over an arbitrary field*](https://doi.org/10.1142/S0219498814500042), *Journal of Algebra and Its Applications* **13** (2014), no. 6, article 1450004; Zbl 1300.16022. Locators for [arXiv:1310.8563v4](https://arxiv.org/pdf/1310.8563v4): Theorem 1 on p. 1; Definition 1 and Lemmas 1–2 on p. 2; Lemma 6 on p. 5, Lemmas 9–11 on pp. 6–8 and the proof of Theorem 1 on p. 8.
- For the Lean operations only: [`FreeAlgebra.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L368), [`Matrix.scalar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Basic.lean#L202) and [`Matrix.trace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Trace.lean#L42).
