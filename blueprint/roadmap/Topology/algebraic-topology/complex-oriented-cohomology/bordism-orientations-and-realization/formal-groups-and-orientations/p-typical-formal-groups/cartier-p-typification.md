# Cartier p-typification by a strict coordinate change

Fix a prime $p$. Every one-dimensional commutative formal group law $F$
over a commutative $\mathbb Z_{(p)}$-algebra $R$ has a canonical strict
isomorphism $f:F\to F^{(p)}$ to a $p$-typical law. This construction is
compatible with maps of coefficient rings and is the identity when $F$
is already $p$-typical.

For the universal law over $L_{(p)}$, its inverse coordinate is

$$
f^{-1}(x)=\mathop{\sum}_{q\geq1,\,p\nmid q}{}^F
[\mu(q)]_F(f_q(x)),
$$

where $\mu$ is the Möbius function. For negative integers the integer
series uses the formal inverse of $F$.

## Proof sketch

The order bound $f_q\in x^qL_{(p)}[[x]]$ makes every coefficient of the
infinite formal sum a finite calculation. Its linear coefficient is one.
Successive coefficient equations, each with leading coefficient one,
construct an integral compositional inverse $f$.

In the rationalization, applying the logarithm to the displayed sum gives

$$
\log_F(f^{-1}(x))=
\sum_{n\geq1}\left(\sum_{q\mid n,\,p\nmid q}\mu(q)\right)m_{n-1}x^n
=\sum_{r\geq0}m_{p^r-1}x^{p^r}.
$$

The Möbius divisor sum gives the last equality. Conjugate $F$ by $f$.
Its logarithm has only $p$-power exponents, so the torsion-free criterion
proves that this integral law is $p$-typical. Specialization of universal
coefficients gives the construction over every $R$, including rings with
$p$-torsion, and makes its naturality explicit.

If $F$ is $p$-typical and $q>1$ is prime to $p$, choose a prime $s\mid q$.
Group the $q$ roots into cosets of the subgroup of $s$th roots. The
$F$-sum in each coset is zero by the $s$-average vanishing condition,
applied to a scalar multiple of $x$. Hence $f_q=0$. Only the $q=1$ term
remains in the coordinate formula, so $f$ is the identity.

## Depends on

- [p-typical formal group laws](../../../p-typical-formal-groups.md)
- [Strict isomorphisms of formal group laws](../../../formal-group-isomorphisms.md)
- [Lazard ring](../../../lazard-ring.md)

## Proof depends on

- [Division by a unit integer in a formal group](formal-group-unit-integer-division.md)
- [Integral descent and order of a root average](formal-group-root-average-descent.md)
- [Logarithm of a root average](formal-group-root-average-logarithm.md)
- [The torsion-free logarithm criterion for p-typicality](p-typical-logarithm-characterization.md)
- [Möbius sum over the divisors prime to a given prime](../../../../../../Algebra/polynomials/deep-power-sum-congruences/sum-moebius-divisors-not-dvd-prime.md)
- [The Lazard coefficient quotient represents formal group laws](../lazard-universal-property.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Theorem A2.1.18, equations A2.1.23–24, and the complete Möbius calculation, pp. 348–349.
