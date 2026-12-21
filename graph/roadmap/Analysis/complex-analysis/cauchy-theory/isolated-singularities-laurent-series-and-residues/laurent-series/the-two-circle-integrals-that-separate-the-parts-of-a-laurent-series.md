# Two circle integrals separate the parts of a Laurent series

Let $f$ be holomorphic on $r<|z-p|<R$, where $0\le r<R\le\infty$. Choose radii $r<s_1<s_2<R$, and for each integer $n$ put $c_n=\frac{1}{2\pi i}\oint_{|\zeta-p|=s}\frac{f(\zeta)}{(\zeta-p)^{n+1}}\,d\zeta$, with $s=s_2$ when $n\ge0$ and $s=s_1$ when $n<0$. For $z$ strictly between these circles, put

$$I_s(z)=\frac{1}{2\pi i}\oint_{|\zeta-p|=s}\frac{f(\zeta)}{\zeta-z}\,d\zeta,$$

with both circles traversed counterclockwise. Then

$$I_{s_2}(z)=\sum_{n\ge0} c_n(z-p)^n,\qquad -I_{s_1}(z)=\sum_{m\ge1} c_{-m}(z-p)^{-m}.$$

Thus $f(z)=I_{s_2}(z)-I_{s_1}(z)$. The constant coefficient belongs to the outer-circle term. No value of $f$ in the hole is needed.

## Depends on

- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): use the restriction of $f$ to each circle as the density and divide by $2\pi i$.
- [Is Piecewise C1 circle Path](../../winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md): both circles have their positive orientation; subtracting the inner integral reverses its contribution.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): radii and the distance from the center use the usual complex modulus.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on the open annulus means a complex derivative at each of its points.

## Proof depends on

- [Circle integrals of functions with simple poles](../residue-theorem/circle-integral-eq-sum-residue-of-simple.md): for the winding calculation alone, integrate $1/(\zeta-a)$ on a circle containing $a$ in its interior: its unique pole there has residue $1$. This does not apply the disc theorem to $f$ inside the hole.
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): a circle has index zero outside it. The outer-minus-inner cycle therefore has index one at $z$ and zero off the given annulus.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): apply the homological Cauchy formula to the difference of the circles, not to either separately. To use the single-path version, join the circles by a radial segment avoiding $z$ and return over the same segment. The connector contributions cancel in both the winding number and the integral.
- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): on the outer circle expand the kernel in $(z-p)/(\zeta-p)$; on the inner circle expand the negative kernel in $(\zeta-p)/(z-p)$. Both ratios have constant modulus less than one on the respective contours. These give powers starting at $0$ and $-1$, respectively.
- [ML estimate for contour integrals](../../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the geometric tail tends uniformly to zero on each circle, and the remaining continuous factors are bounded there. The contour estimate lets one integrate the expansions term by term.

## Related topics

- [Laurent expansion on an annulus](../laurent-expansion.md): existence of a Laurent representation alone does not specify which contour integral gives each part.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=105), v1.10 (November 5, 2026), §4.4, proof of Theorem 4.4.2, printed pp. 105–106, especially the two geometric expansions on either side of the page break; [statement and coefficient convention, p. 104](https://www.jirka.org/ca/ca.pdf#page=104).
- Pinned Mathlib gives the [interior expansion for one Cauchy integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L713-L722).
