# The coefficient of the linear term tests simplicity

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Consider a polynomial over $F$ of the $q$-linearized form $L(X)=\sum_{j=0}^k a_j X^{q^j}$ with $a_j\in F$. Every subspace polynomial relative to $F$ has $a_0\ne0$. Conversely, if $L$ is monic and $a_0\ne0$, it is a subspace polynomial relative to its splitting field. The converse concerns that splitting field, not necessarily $F$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [A subspace polynomial relative to a finite field](subspace-polynomial.md)
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)

## Proof depends on

- [Root multiplicity of a polynomial](root-multiplicity.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [When zero is a simple root of a linearized polynomial](simple-zero.md)
- [A polynomial of degree $n$ has a splitting field of degree at most $n!$](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/splitting-field-degree-at-most-factorial.md) — finite degree
- [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md) — degree over $\mathbb F_q$
- [An injective coefficient map preserves root multiplicity](multiplicity-under-embedding.md)
- [All roots of a nonzero linearized polynomial have the same multiplicity](root-space-and-multiplicity.md)

## Related results

- [Double root criterion](../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md)
- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/divisibility.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; locators in arXiv:1404.7739v3, §II: standing notation, p. 2; Definitions 1–2, Lemma 1 and its proof, and Theorem 1, p. 3. The converse retains the monicity convention of Definition 2.
