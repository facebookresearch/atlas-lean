# The method of images on an interval

Let $k>0$ and, for $t>0$, $G_t(v)=e^{-v^2/(4kt)}/\sqrt{4\pi kt}$, the [Gaussian of diffusivity $k$](../fick-diffusion/gauss.md), so that $\int_{\mathbb R}G_t=1$. Let $L>0$, $s_0,s_L\in\{-1,+1\}$, let $g$ and $H$ be as on the page on the [reflected extension](reflected-extension-of-interval-data.md), and put

$$
K_t(x,y)=\sum_{n\in\mathbb Z}(s_0s_L)^n\bigl[G_t(x-y-2nL)+s_0G_t(x+y-2nL)\bigr].
$$

For every $t>0$ the series converges absolutely and uniformly in $x,y\in[0,L]$, and for $x\in[0,L]$

$$
\int_{\mathbb R}G_t(x-y)H(y)\,dy=\int_0^LK_t(x,y)g(y)\,dy .
$$

## Depends on

- [The reflected extension of data on an interval](reflected-extension-of-interval-data.md)
- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the uniform convergence of the series
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the passage from finitely many images to the integral over the line
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md), for the summability of the Gaussian majorant
- [Translation invariance of Lebesgue measure](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md), for the substitutions $y=2nL\pm y'$
- Lebesgue measure on the line is invariant under $y\mapsto-y$ (`MeasureTheory.Measure.measurePreserving_neg` with `volume` in Mathlib), for the same substitutions with the sign $-$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- H. S. Carslaw, *Introduction to the Mathematical Theory of the Conduction of Heat in Solids*, 2nd ed., Macmillan, 1921, §75 II, (1), pp. 158–159, for the image sums when both endpoints are held at zero, as background.
- The statement in this form and its proof are derived here.
