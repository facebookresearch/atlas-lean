# Monomial Bézout kernel from vanishing derivatives

Let $P,Q$ be nonzero, nonproportional polynomials over a field $K$ of characteristic zero, $n=\max(\deg P,\deg Q)$, and $g$ their monic gcd. Let $L/K$ be a field extension in which $g$ splits. Write $v_j(\alpha)$ for the column whose entry $i$ is the $j$th ordinary derivative of $t^i$ evaluated at $\alpha$, for $0\le i<n$. In the increasing monomial basis,

$$
\ker_L B(P,Q)=\operatorname{span}_L\{v_j(\alpha):g(\alpha)=0,\ 0\le j<m_\alpha(g)\}.
$$

Here $\alpha$ runs through the distinct roots in $L$. The empty span is zero.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Every polynomial over a field has a splitting field](../../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Submodule](../../../../modules/submodule.md)
- The monic greatest common divisor of two nonzero polynomials is the monic common divisor divisible by every common divisor.
- [Root multiplicity of a polynomial](../../../../zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-multiplicity.md).
- The ordinary formal derivative sends $t^i$ to $it^{i-1}$ for $i>0$ and constants to zero, extending linearly. Its zeroth iterate is the identity.
- For a matrix over $K$ and an extension $L/K$, use the same entries mapped into $L$. The kernel over $L$ consists of the columns over $L$ sent to zero by this matrix.

## Proof depends on

- [Column space of the monomial Bézout matrix](column-space-of-the-monomial-bezout-matrix.md)
- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)
- The coefficient of $s^j$ in $f(\alpha+s)$ is the order-$j$ Hasse derivative of $f$ evaluated at $\alpha$, by the binomial theorem. In characteristic zero $j!$ is invertible.
- Powers of distinct monic linear factors are pairwise coprime. Divisibility by each implies divisibility by their product.
- Under the nondegenerate bilinear pairing $v^{\mathsf T}w$ in finite dimension, taking the orthogonal complement twice recovers a subspace. For a symmetric matrix its kernel is the orthogonal complement of its column space.

## Expansion

Check the use of ordinary rather than Hasse derivatives. Pass the gcd identity to the extension, swap the two inputs if necessary, and identify the polynomials orthogonal to all derivative columns before taking a second orthogonal complement.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, *The null space of the Bezout matrix in any basis and gcd’s*, arXiv:1402.4952v1, for the monomial kernel formula.
