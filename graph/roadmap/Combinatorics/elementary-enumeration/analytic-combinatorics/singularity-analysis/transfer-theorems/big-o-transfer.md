# Big-O transfer in a Delta domain

Let $F$ be holomorphic on a Delta domain $D$ at $1$ and let $a,b\in\mathbb R$. Suppose that for some $C,\delta>0$, with $\delta<1$, every $w\in D$ with $0<r=|1-w|<\delta$ satisfies

$$
 |F(w)|\le C r^{-a}\bigl(\log(1/r)\bigr)^b.
$$

Then the ordinary Taylor coefficients at $0$ satisfy $[w^n]F(w)=O(n^{a-1}(\log n)^b)$ as $n\to\infty$. The local bound must hold throughout the indicated neighbourhood in $D$, not only on the real radius. There are no excluded integral values of $a$.



## Expansion

Choose the outer radius strictly between $1$ and the Delta radius, and the side angle strictly between the Delta angle and $\pi/2$. Deform the coefficient circle in the punctured Delta domain. Apply the quantitative local contour bound on the small arc and the parts of the straight sides lying within the neighbourhood of the hypothesis; the resulting bound carries the given $C$. On the remaining side pieces and outer arc, compactness gives a bound on $F$ and the kernel gives exponential decay.

## Depends on

- [Delta domains](delta-domain.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-contour-bound-for-delta-transfer.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Theorem VI.3(i) and its proof, pp. 390–392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 391, side-integral factor and kernel exponent](https://ac.cs.princeton.edu/errata).
