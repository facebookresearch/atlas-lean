# Common roots and their multiplicities span the Bézout kernel

Let $P,Q$ be nonzero, nonproportional polynomials over a field $K$ of characteristic zero. Set $n=\max(\deg P,\deg Q)$ and choose an ordered basis $\Phi=(\phi_i)_{i=0}^{n-1}$ of $K[t]_{<n}$. Work in a splitting field $L$ for the monic gcd of $P$ and $Q$. The kernel over $L$ of $B_\Phi(P,Q)$ is spanned by the columns

$$\bigl(\phi_i^{(j)}(\alpha)\bigr)_{0\le i<n},\qquad 0\le j<m_\alpha,$$

one block for each distinct root $\alpha$ of the gcd, where $m_\alpha$ is its multiplicity in that gcd. The derivatives are ordinary formal derivatives of order $j$; order zero means evaluation of the basis polynomials themselves.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Every polynomial over a field has a splitting field](../../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Submodule](../../../../modules/submodule.md)
- [Linear map](../../../../modules/linear-map.md)
- The monic greatest common divisor of two nonzero polynomials is the monic common divisor divisible by every common divisor.
- [Root multiplicity of a polynomial](../../../../zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-multiplicity.md).
- The ordinary formal derivative sends $t^i$ to $it^{i-1}$ for $i>0$ and constants to zero, extending linearly. Its zeroth iterate is the identity.
- For a matrix over $K$ and an extension $L/K$, use the same entries mapped into $L$. The kernel over $L$ consists of the columns over $L$ sent to zero by this matrix.

## Proof depends on

- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Changing polynomial basis gives a congruence of Bézout matrices](change-of-basis.md)
- [Monomial Bézout kernel from vanishing derivatives](monomial-kernel-from-vanishing-derivatives.md)
- [Changing basis in a derivative column](changing-basis-in-a-derivative-column.md)
- A basis change matrix is invertible and stays invertible over a field extension. An invertible linear map takes a span to the span of the transformed vectors.

## Expansion

Check the order of the bases and the derivative normalization against the source. With $M(t)=(1,t,\ldots,t^{n-1})$ and $\Phi(t)=M(t)C$, use $B_M=C B_\Phi C^{\mathsf T}$ to send the monomial kernel onto the required kernel by $C^{\mathsf T}$. Apply this same map to the derivative columns.

## Related results

- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §3, nonzero and nonproportional convention, p. 3; §3.1, Theorem 1, p. 4, and §3.2, Lemma 1 and Corollary 1, pp. 4–5. The root columns are taken over a field containing the common roots. The source is an unrefereed preprint.
