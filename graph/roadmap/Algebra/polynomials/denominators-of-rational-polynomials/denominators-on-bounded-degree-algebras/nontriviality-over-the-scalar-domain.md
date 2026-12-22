# Nontriviality of integer-valued polynomials on algebras of bounded integral degree

Let $D$ be a commutative domain, $K$ its field of fractions, and $A$ a unital $D$-algebra with central scalars. Suppose the underlying $D$-module of $A$ is torsion-free. In $K\otimes_D A$ identify $A$ with its image under $a\mapsto 1\otimes a$, and $K$ with the scalar copy $c\mapsto c\otimes 1$. Assume $A\cap K=D$ under these identifications (Definition 2.1).

A polynomial $f\in K[X]$ can be evaluated at $a\in A$ in this ambient algebra. Put

$$
\operatorname{Int}_K(A)=\{f\in K[X]: f(a)\in A\ \text{for every }a\in A\},\qquad
\operatorname{Int}(D)=\{f\in K[X]: f(d)\in D\ \text{for every }d\in D\}.
$$

Both rings contain $D[X]$. Here **nontrivial** means strictly larger than $D[X]$ (Definition 1.1); the entries being compared are polynomials, not the functions they induce.

**Peruginelli–Werner, Theorem 2.12.** Assume there is one integer $n\ge1$ such that for each $a\in A$ there is a monic $P_a\in D[X]$ of degree at most $n$ with $P_a(a)=0$ (bounded integral degree, Definition 2.6). Then

$$
\operatorname{Int}_K(A)\supsetneq D[X]\quad\Longleftrightarrow\quad\operatorname{Int}(D)\supsetneq D[X].
$$

In particular, under the same torsion-free and scalar-intersection hypotheses, a finite set spanning $A$ **as a $D$-module** suffices: its cardinality bounds the required monic degrees. The conclusion does not assert that every polynomial taking $D$ into $D$ also takes $A$ into $A$.

## Depends on

- Use [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md) in the commutative case, and identify $D$ with its image as in [The canonical map into the field of fractions is injective](../../../rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md).
- The [Torsion submodule](../../../modules/torsion-submodule.md) of $A$ is zero. The scalar extension used for evaluation is the module $K\otimes_D A$ of [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md), with multiplication induced by that of $A$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives $D[X]$ and $K[X]$. The criterion uses [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../../../RingTheory/integral-extensions/integral-extension.md) **with a common bound on the degrees**, not integrality alone.
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md) describes the special case; the determinant argument for multiplication by $a$ is the one in [Cayley–Hamilton with coefficients in powers of an ideal](../../../../RingTheory/modules/nakayama-and-finite-modules/ideal-controlled-annihilating-polynomial.md), using the unit ideal.

## Proof depends on

- Lemma 2.7 shows $\operatorname{Int}_K(M_n(D))\subseteq\operatorname{Int}_K(A)$: for a fraction $g/d$ taking integral matrix values, a monic annihilator of $a$ padded to degree $n$ divides $g$ modulo $d$, so $g(a)\in dA$ (p. 4).
- Proposition 2.11 constructs a polynomial outside $D[X]$ taking $M_n(D)$ into itself from the scalar nontriviality criterion, using annihilating polynomials over finite residue fields and a uniform power that annihilates matrices with entries in the [Nilradical of a commutative ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) after reduction modulo the conductor (pp. 4–5). Conversely, restriction to $D$ takes values in $A\cap K=D$, so $\operatorname{Int}_K(A)\subseteq\operatorname{Int}(D)$ (pp. 1–2).

## Expansion

State the two rings inside the same polynomial ring and formalize the two implications of Theorem 2.12, retaining the uniform bound on monic annihilators in the matrix argument.

## Related results

- [Testing a family of characteristic polynomials modulo the denominator](https://github.com/facebookresearch/atlas-lean/blob/382197f9c194649693fa65d4f513e4cbf677d980/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/integer-valued-polynomials-on-matrix-rings/family-test.md) tests a specified rational polynomial on classes of matrices.
- [Testing integral values on algebraic integers of exact degree](https://github.com/facebookresearch/atlas-lean/blob/79fb9e082ea73aa7419d7434d5a373c974fd6673/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/exact-degree-integrality-tests/testing-at-exact-degree.md) concerns sets of algebraic integers, rather than existence of nontrivial polynomials on a given algebra.

## Sources

- Giulio Peruginelli and Nicholas J. Werner, *Non-triviality conditions for integer-valued polynomial rings on algebras*, *Monatshefte für Mathematik* **183** (2017), no. 1, 177–189. DOI `10.1007/s00605-016-0951-8`; Zbl 1364.13018. Locators for [arXiv:1604.06912v2](https://arxiv.org/abs/1604.06912v2): evaluation and scalar-intersection setup, p. 1; the containment $\operatorname{Int}_K(A)\subseteq\operatorname{Int}(D)$, pp. 1–2; Definitions 1.1 and 2.1 and the introduction’s attribution of the module-finite case to Theorem 2.12, p. 2; Definition 2.6, p. 3 and the module-finite observation on p. 4; Lemma 2.7, p. 4; Proposition 2.11 and proof, pp. 4–5; Theorem 2.12, p. 5.
