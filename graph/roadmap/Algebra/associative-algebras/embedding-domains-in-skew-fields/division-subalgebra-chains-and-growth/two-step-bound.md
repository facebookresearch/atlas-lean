# Two-step bound for chains of division subalgebras

Let $K$ be a field. Let $A$ be a finitely generated $K$-algebra without zero divisors, with $1\ne0$, and assume $\operatorname{GKdim}_K(A)<3$. Write $Q(A)$ for its quotient division algebra. Consider a chain of division $K$-subalgebras

$$K=D_0\subseteq D_1\subseteq\cdots\subseteq D_m\subseteq Q(A).$$

**Theorem (Bell, 1.2).** Suppose that for every $i$ from $1$ to $m$, a finite set generates $D_i$ as a division algebra over $K$, and $D_i$ has infinite dimension over $D_{i-1}$ with scalars acting on the **left**. Then $m\le 2$. The last member need not be all of $Q(A)$, and the final inclusion into $Q(A)$ is not counted as another step.

## Depends on

- [Finitely generated algebra](../../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) uses a finite set of algebra generators with central scalars from $K$. Here [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md) does not require that products commute. A domain of finite GK dimension as above has a classical quotient division algebra (p. 1); in the [Right Ore ring](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-ore-ring.md) convention its fractions are $ab^{-1}$ with $a,b\in A$ and $b\ne0$.
- Choose a finite-dimensional generating subspace $V\subseteq A$ containing $1$. The product $V^n$ is the $K$-span of all products of $n$ elements of $V$ (`Submodule.mul_def`), and $\operatorname{GKdim}_K(A)=\limsup_{n\to\infty}\log(\dim_K V^n)/\log n$ (p. 1). For a division subalgebra not necessarily finitely generated as an ordinary algebra, GK dimension is measured by taking the supremum of such growth dimensions over its finitely generated $K$-subalgebras.
- A division subalgebra contains $K$ and is closed under the ring operations and inverses of nonzero elements; see [Subfield](../../../rings-and-fields/subfield.md) for this division-subring convention. Generation here means taking the smallest such subring containing the generators, not just their polynomial expressions. The negation of [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) means that no finite list spans $D_i$ using coefficients on the left from $D_{i-1}$.

## Proof depends on

- The word-growth argument on p. 7 uses the left-handed version of Remark 1: at an infinite left-dimensional step, words of length at most $n$ in a finite division-generating set containing $1$ supply $n$ elements independent over the preceding division ring.
- For the first two steps, take $b_1,\ldots,b_n$ in $D_1$ independent over $K$ and $a_1,\ldots,a_n$ in $D_2$ left-independent over $D_1$; grouping a relation among the products $b_j a_i$ first by $i$ gives a [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) over $K$ of size $n^2$ in word length at most $2n$, so $\operatorname{GKdim}_K(D_2)\ge2$.
- Theorem 1.3 then makes $Q(A)$ finite-dimensional on the left over $D_2$, precluding a third division subalgebra of infinite left dimension over $D_2$.
- [Quadratic word growth from two infinite left-dimensional steps](quadratic-word-growth-from-two-steps.md)
- [Finite left dimension over a division subalgebra of GK dimension at least two](finite-left-dimension-over-gk-two.md)

## Expansion


The left-independent word estimate and the quadratic growth lemma isolate how the first two steps force $\operatorname{GKdim}_K(D_2)\ge 2$. Bell’s finite-left-dimension theorem then rules out a third step. Expand the argument for the word-length cutoff and the denominator-clearing, independent-product, and filtration-growth estimates used in the finite-left-dimension theorem (Bell, Lemmas 2.1–2.3 and proof of Theorem 1.3, pp. 3–6).

## Related results

- [Left algebraicity over each maximal subfield](https://github.com/facebookresearch/atlas-lean/blob/88d5e63fbd074b7495d6fc6d4acd42ad46c5d914/graph/roadmap/Algebra/associative-algebras/embedding-domains-in-skew-fields/free-subalgebras-and-maximal-subfields/left-algebraicity-over-maximal-subfields.md) relates the absence of a free subalgebra to one-sided algebraicity under different hypotheses; it is not the chain-length bound.

## Sources

- Jason P. Bell, [*Division algebras of Gelfand–Kirillov transcendence degree 2*](https://doi.org/10.1007/s11856-009-0039-4), *Israel Journal of Mathematics* **171** (2009), 51–60. Locators for [arXiv:math/0702119v2](https://arxiv.org/abs/math/0702119v2): growth and the quotient division algebra p. 1; Theorem 1.2 pp. 2–3; Theorem 1.3 p. 3; Remark 1 p. 4; proof of Theorem 1.2 p. 7.
