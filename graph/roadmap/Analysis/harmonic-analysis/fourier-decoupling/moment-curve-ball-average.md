# Averaged decoupling quantity for the moment curve

Let $n\ge2$ be an integer, $M_n=n!$ and $K\ge2M_n$ an integer. Fix the $M_n$ nonadjacent intervals $I_i$ of length $1/K$ and the complex-valued $g\in L^1([0,1])$ used in the [multiscale quantity $D_t$](moment-curve-multiscale-decoupling-quantity.md).

Let $0<\delta\le1$, $1\le p<\infty$ and $q\le s\le r$ be real. For a ball $B^r\subset\mathbb R^n$ of radius $\delta^{-r}$, choose a [finitely overlapping cover](moment-curve-ball-cover.md) $\mathcal B_s(B^r)$ by balls $B^s$ of radius $\delta^{-s}$. At scales where each $D_2(q,B^s,g)$ is defined, set

$$
A_p(q,B^r,s,g)
=
\left(
\frac1{|\mathcal B_s(B^r)|}
\sum_{B^s\in\mathcal B_s(B^r)}
D_2(q,B^s,g)^p
\right)^{1/p}.
$$

The denominator counts balls, not volume. With $g$ fixed, write $A_p(q,B^r,s)$. For the one-ball cover at $s=r$ the notation is $A_p(q,B^r,r)=D_2(q,B^r)$.

## Depends on

- [Ball covers for moment-curve decoupling](moment-curve-ball-cover.md)
- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Multiscale decoupling quantity for separated moment-curve intervals](moment-curve-multiscale-decoupling-quantity.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Sources

- J. Bourgain, C. Demeter and L. Guth, [*Proof of the main conjecture in Vinogradov's mean value theorem for degrees higher than three*](https://arxiv.org/pdf/1512.01565v3#page=17), §2, p. 3 (cardinality), §6, Lemma 6.3, p. 7 ($M_n$), and §8, pp. 16–17 (intervals, $D_t$, $A_p$ and the equal-scale convention before Theorem 8.3). The [arXiv listing](https://arxiv.org/abs/1512.01565v3), read 19 December 2026, identifies v3 of 1 April 2016 as the final version accepted for the Annals of Mathematics.
- J. Bourgain, C. Demeter and L. Guth, [*Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*](https://doi.org/10.4007/annals.2016.184.2.7), Ann. of Math. 184(2) (2016), 633–682, §8, definition of $A_p$ before Theorem 8.3 (not read; unverified).
