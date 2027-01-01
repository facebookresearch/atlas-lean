# Gaussian overlap from the covariance-adjusted uncertainty deficit

Let $f$ be a locally absolutely continuous complex function on $\mathbb R$ with $\|f\|_2=1$ and $f',xf\in L^2$. Put $m=\int x|f|^2\,dx$ (the center), $p=\int\operatorname{Im}(\bar f f')\,dx$ (the mean momentum), and $y=x-m$. Define the position variance, momentum variance and covariance by

$$
 V=\int y^2|f|^2\,dx,\qquad W=\int|f'-ipf|^2\,dx,\qquad C=\int y\operatorname{Im}(\bar f f')\,dx.
$$

Then $V>0$. The normalized Gaussian with the matching center, mean momentum, position variance and quadratic phase is

$$
 G(x)=(2\pi V)^{-1/4}\exp\!\left(-\frac{y^2}{4V}+ipy+i\frac{C}{2V}y^2\right).
$$

Its squared overlap with $f$ satisfies

$$
 1-|\langle G,f\rangle|^2\ \le\ VW-C^2-\tfrac14.
$$

Thus a small covariance-adjusted uncertainty deficit forces $f$ close to this particular Gaussian line: the left side is the squared distance to $\mathbb CG$. The deficit vanishes exactly when $f=e^{i\theta}G$ for some real $\theta$. No second derivative of $f$ is required.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): $f$ is locally absolutely continuous, that is, absolutely continuous on every bounded closed interval.

## Proof depends on

- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md)
- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

A good expansion links:

- Integration by parts $\operatorname{Re}\int(x-c)\bar\varphi\varphi'\,dx=-\tfrac12\|\varphi\|_2^2$ for locally absolutely continuous $\varphi$ with $\varphi,\varphi',x\varphi\in L^2$, with vanishing boundary terms (no page yet).
- Removing the linear and quadratic phase: for $\psi=py+Cy^2/(2V)$ and $v=e^{-i\psi}f$, $\|v'\|_2^2=W-C^2/V$ (no page yet).
- The deficit as a squared residual: $VW-C^2-\tfrac14=V\|v'+\tfrac{y}{2V}v\|_2^2$ (no page yet).
- The weighted inequality $\int|h-h(m)|^2w\le V\int|h'|^2w$ for the locally absolutely continuous function $h=v/\sqrt{w}=e^{-i\psi}f/\sqrt{w}$, where $w$ is the Gaussian density of mean $m$ and variance $V$ (no page yet).
- The mean, mean momentum, variance and covariance of the Gaussian $G$ of the page (no page yet).
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Heisenberg's uncertainty principle about the mean position](heisenberg-uncertainty-centered.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), for the setting: §7.1, Theorem 7.11 and (7.18), printed p. 193, for the centered position and momentum spreads of a function, and (8.13), printed p. 209, for the Gaussian profile without quadratic phase.

- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §3, identity (3.9), p. 215 (attributed there to de Bruijn), with the transformations in §0, (0.2), p. 208. Translation, modulation and dilation give the inequality and equality case at zero covariance from the Hermite moment identity.

The quadratic phase correction, the covariance-adjusted deficit and its bound in terms of the matched chirped Gaussian, including the general equality case, are derived here.
