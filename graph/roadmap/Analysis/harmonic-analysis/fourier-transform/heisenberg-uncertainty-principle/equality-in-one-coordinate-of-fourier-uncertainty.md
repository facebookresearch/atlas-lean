# Equality in one coordinate of Fourier uncertainty

Fix a coordinate $j$ in $\mathbb R^n$, $n\ge1$, and let $a,b\in\mathbb R$. Write $s=x_j$ and $y$ for the remaining coordinates. For every complex Schwartz function $f$, with the unitary angular-frequency Fourier transform $\widehat f(p)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ip\cdot x}f(x)\,dx$,

$$
\|(x_j-a)f\|_2\,\|(p_j-b)\widehat f\|_2\ \ge\ \tfrac12\|f\|_2^2.
$$

A nonzero $f$ attains equality if and only if there is **one** $c>0$ and a nonzero Schwartz function $g$ of the transverse variables such that

$$
f(s,y)=e^{ibs-c(s-a)^2/2}\,g(y).
$$

For $n=1$, $g$ is a constant. For $n>1$ the transverse profile need not be Gaussian, but the width in the selected coordinate cannot depend on the transverse point. The zero function also gives equality.

## Depends on

- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md)

## Proof depends on

- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md)
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md)

## Related topics

- [Minimum uncertainty and free spreading of a Gaussian packet](../../../../Physics/quantum-theory-and-statistics/uncertainty-and-exchange/minimum-uncertainty-and-free-gaussian-spreading.md): in one spatial dimension there is no transverse factor; this page also follows the packet in time.

## Expansion

A good expansion links:

- a page defining the Schwartz space of complex functions on $\mathbb R^n$;
- a page for the Fourier transform of a partial derivative of a Schwartz function, $\widehat{\partial_j h}(p)=ip_j\widehat h(p)$, in the convention above;
- a page solving the first-order equation $\partial_sf=(ib-c(s-a))f$ in one coordinate, with the solution's transverse factor;
- a page for the inequality above on $\mathbb R^n$ in this convention (Teschl, Theorem 7.11, (7.18), printed p. 193), extending [Heisenberg's uncertainty principle in Fourier form](heisenberg-uncertainty-fourier.md);
- [Integration-by-parts identity for Heisenberg's inequality](schwartz-integral-sq-eq-neg-two-mul.md) and [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), AMS Graduate Studies in Mathematics 157 (2014), §7.1: the Fourier conventions (7.3)–(7.4), pp. 187–188, and the inequality, Theorem 7.11, (7.18), printed p. 193.

- G. B. Folland and A. Sitaram, *The uncertainty principle: a mathematical survey*, J. Fourier Anal. Appl. 3 (1997), §1, Theorem 1.1 and the equality statement following (1.2), pp. 209–210: in one dimension equality selects translated and modulated Gaussians. Corollary 2.6 on p. 213 gives the one-coordinate inequality in higher dimensions.

For dimension greater than one, the equality classification with a single Gaussian width and an arbitrary nonzero transverse Schwartz factor is derived here.
