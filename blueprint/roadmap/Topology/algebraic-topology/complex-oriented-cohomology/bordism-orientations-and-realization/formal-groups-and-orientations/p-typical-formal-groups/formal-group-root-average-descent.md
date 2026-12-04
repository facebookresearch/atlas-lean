# Integral descent and order of a root average

For $F/R$ and $q\geq1$ invertible in $R$, the root average $f_q$ is
independent of the chosen primitive $q$th root. Its coefficients belong to
$R$, and $f_q\in x^qR[[x]]$. No torsion-free hypothesis on $R$ is needed.

## Proof sketch

Compute a coefficient of the iterated $F$-sum with independent variables
$z_1,\ldots,z_q$ in place of the roots. Associativity and commutativity make
it a symmetric polynomial over $R$. The integral symmetric-algebra
equivalence expresses it in the elementary symmetric polynomials, without
division. After evaluating at all $q$th roots these elementary symmetric
values are the signed coefficients of $T^q-1$, which lie in $R$. Applying
$[1/q]_F$ preserves this coefficient descent. The complete set of roots
also shows independence of the primitive root.

For the order, work first with the universal law over $L[1/q]$. Lazard
polynomiality makes this ring torsion free. In its rationalization the
logarithm calculation is

$$
\log_F(f_q(x))=\frac1q\sum_{j=1}^{q}\log_F(\zeta_q^j x)
=\sum_{k\geq1}m_{qk-1}x^{qk}.
$$

The logarithm and its inverse both start with $x$, so $f_q$ has order at
least $q$. Injection into the rationalization gives this order over
$L[1/q]$ itself. The classifying map $L[1/q]\to R$ then gives the same
vanishing of coefficients below degree $q$ for every $R$.

## Depends on

- [The root-of-unity average of a formal group](formal-group-root-of-unity-average.md)

## Proof depends on

- [Integral symmetric polynomial algebra equivalence](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomial-algebra-equivalence.md)
- [Lazard ring](../../../lazard-ring.md)
- [Polynomiality of the Lazard ring](../lazard-ring-polynomiality.md)
- [Formal groups over Q-algebras have a unique logarithm](../formal-group-logarithm-rational.md)
- [The Lazard coefficient quotient represents formal group laws](../lazard-universal-property.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Discussion after A2.1.21, pp. 347–348, and universal-law specialization in the proof of A2.1.18.
