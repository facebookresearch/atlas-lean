# Logarithm of a root average

Let $R$ be a torsion-free commutative ring and $q\geq1$ invertible in $R$.
For a one-dimensional commutative formal group law $F/R$, write
$\log_F(x)=\sum_{n\geq1}m_{n-1}x^n$ over $R\otimes_{\mathbb Z}\mathbb Q$.
Then

$$
\log_F(f_q(x))=\sum_{k\geq1}m_{qk-1}x^{qk}.
$$

## Proof sketch

The logarithm sends formal-group sums to ordinary sums and sends
$[1/q]_F$ to division by $q$. Thus the coefficient of $x^n$ is
$m_{n-1}q^{-1}\sum_{j=1}^{q}\zeta_q^{jn}$. This finite sum is $q$ when
$q\mid n$ and zero otherwise: in the latter case it is a geometric sum
of a nontrivial $q$th root. The identity can first be checked in
$\mathbb Q(\zeta_q)$ and then extended to the coefficient algebra.

## Depends on

- [The root-of-unity average of a formal group](formal-group-root-of-unity-average.md)
- [Formal groups over Q-algebras have a unique logarithm](../formal-group-logarithm-rational.md)

## Proof depends on

- [Integral descent and order of a root average](formal-group-root-average-descent.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, The complete logarithm and root-sum calculation after A2.1.21, p. 348.
