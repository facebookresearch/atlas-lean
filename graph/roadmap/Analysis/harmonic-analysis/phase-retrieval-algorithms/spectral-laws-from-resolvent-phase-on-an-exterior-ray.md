# Spectral laws from resolvent phase on an exterior ray

Let $a\in\mathbb R$ be known and $\mu$ a probability measure with compact support contained in $(a,\infty)$. Its scalar resolvent is $m(z)=\int (E-z)^{-1}\,d\mu(E)$. At each positive frequency $y$ observe only $\theta(y)=\arg m(a+iy)$, with its actual first-quadrant value, not its modulus or either component. The phase on that single exterior ray determines the entire law. The normalization to unit mass matters: multiplication of a positive measure by a positive constant preserves every phase.

For any reference $c>0$, the values on the real axis to the left of the observation line are

$$ m(a-x)=\frac{1}{x+c}\exp\!\left(\frac{2}{\pi}\int_0^\infty\frac{y[\theta(y)-\arctan(y/c)]}{x^2+y^2}\,dy\right),\qquad x>0.$$

## Proof depends on

- [Compactly supported measures are determined by their moments](../integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md): the law of $(1+E-a)^{-1}$ is recovered from its moments, which the real-axis values give.
- [Cauchy's theorem for cycles](../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md): vanishing contour integrals over the boundary of a half-disc.

## Expansion

A good expansion links pages for:

- Cauchy's integral formula for a function holomorphic on a neighbourhood of a closed half-disc.
- The real-axis formula above, from the values of $\log\big((w+c)\int(E-a+w)^{-1}\,d\mu(E)\big)$ on the imaginary axis.
- Moments of $(1+E-a)^{-1}$ from the derivatives of $m(a-x)$ at $x=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorems 3.22–3.23, (3.102)–(3.104), printed p. 123, for the finite positive Borel transform, its mass normalization and inversion from complex transform values. The main result is derived here.
