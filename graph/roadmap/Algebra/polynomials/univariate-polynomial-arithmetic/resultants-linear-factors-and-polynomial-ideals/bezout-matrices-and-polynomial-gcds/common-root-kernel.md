# Common roots and their multiplicities span the Bézout kernel

Let $P,Q$ be nonzero, nonproportional polynomials over a field $K$ of characteristic zero. Set $n=\max(\deg P,\deg Q)$ and choose an ordered basis $\Phi=(\phi_i)_{i=0}^{n-1}$ of $K[t]_{<n}$. Work in a splitting field $L$ for the monic gcd of $P$ and $Q$. The kernel over $L$ of $B_\Phi(P,Q)$ is spanned by the columns

$$\bigl(\phi_i^{(j)}(\alpha)\bigr)_{0\le i<n},\qquad 0\le j<m_\alpha,$$

one block for each distinct root $\alpha$ of the gcd, where $m_\alpha$ is its multiplicity in that gcd. The derivatives are ordinary formal derivatives of order $j$; order zero means evaluation of the basis polynomials themselves.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Every polynomial over a field has a splitting field](../../../../../FieldTheory/extensions-and-closure/splitting-field-existence.md)
- [Submodule](../../../../modules/submodule.md)
- [Linear map](../../../../modules/linear-map.md)

## Proof depends on

- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Changing polynomial basis gives a congruence of Bézout matrices](change-of-basis.md)

## Expansion

The missing proof inputs are the monomial-basis kernel description in §3.1, Theorem 1, and the change-of-basis rule for derivative columns in §3.2, Lemma 1. If $\Phi(t)=(1,t,\ldots,t^{n-1})C$, the needed rule takes the monomial column of order-$j$ derivatives at $\alpha$ to the corresponding column for $\Phi$ by left multiplication by $C^{\mathsf T}$. The statement also needs polynomial gcd, root multiplicity, iterated formal differentiation, and the matrix kernel after extending scalars.

## Related results

- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)
- [Comparing repeated ordinary differentiation with a Hasse derivative](https://github.com/facebookresearch/atlas-lean/blob/2466ec63393c2e6b2a3f10e1414def9d65540cd1/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)
- [Root count with multiplicity detects splitting](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/counting-roots.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §3, nonzero and nonproportional convention, p. 3; §3.1, Theorem 1, p. 4, and §3.2, Lemma 1 and Corollary 1, pp. 4–5. The root columns are taken over a field containing the common roots.
