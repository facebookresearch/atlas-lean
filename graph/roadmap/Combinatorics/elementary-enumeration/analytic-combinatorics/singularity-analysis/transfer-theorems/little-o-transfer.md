# Little-o transfer in a Delta domain

Let $F$ be holomorphic on a Delta domain $D$ at $1$, and fix real $a,b$. For $w\in D$ near $1$, put $r=|1-w|$. If

$$
 \frac{|F(w)|}{r^{-a}(\log(1/r))^b}\longrightarrow 0
 \qquad(w\longrightarrow 1,\ w\in D),
$$

then $[w^n]F(w)=o(n^{a-1}(\log n)^b)$ as $n\to\infty$, for ordinary Taylor coefficients at $0$. The limit condition is over the whole dented neighbourhood, with no restriction on the real exponents $a,b$.



## Expansion

Use the quantitative local contour bound, not the final big-O conclusion. For any $\epsilon>0$, choose a fixed sufficiently small neighbourhood in which $|F|\le\epsilon W$; the local estimate there can use the constant for a fixed *larger* segment cutoff. The rest of the deformed contour is a positive distance from the apex and wholly outside the unit circle, so it is exponentially small for each such neighbourhood. Sending $\epsilon$ to zero gives the claim. The split at distance $(\log n)^2/n$ in the source is another way to make the far pieces negligible.

## Depends on

- [Delta domains](delta-domain.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Local contour bounds for Delta transfer](local-transfer-contour-bound.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VI.3, Theorem VI.3(ii), p. 390 and proof, p. 392](https://ac.cs.princeton.edu/home/AC.pdf); [authors’ errata, p. 391, side-integral factor and kernel exponent](https://ac.cs.princeton.edu/errata).
