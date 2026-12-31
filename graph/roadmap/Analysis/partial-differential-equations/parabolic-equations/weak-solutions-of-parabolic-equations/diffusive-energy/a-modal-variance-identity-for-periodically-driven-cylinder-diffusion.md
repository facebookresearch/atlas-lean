# A modal variance identity for periodically driven cylinder diffusion

On $\mathbb R_x\times(\mathbb R/2\pi\mathbb Z)_y$ let the shear $v(y)$ be smooth, real and of mean zero. Fix $\kappa>0$ and $\Omega\ge0$. Start with the product $u_0$ of any probability law on the line of finite variance $V_0$ and uniform probability $dy/(2\pi)$ on the circle. Consider

$$
\partial_t u+v(y)\cos(\Omega t)\partial_x u=\kappa(\partial_x^2 u+\partial_y^2 u).
$$

A weak probability solution is a family of Borel probabilities $(u_t)_{t\ge0}$ with this initial value such that for every smooth test $\phi(x,y)$ compactly supported in $x$ and every $t\ge0$,

$$
\int\phi\,du_t-\int\phi\,du_0
=\int_0^t\int\bigl(\kappa(\phi_{xx}+\phi_{yy})+v(y)\cos(\Omega s)\phi_x\bigr)\,du_s\,ds.
$$

Require narrow continuity, meaning continuity of $t\mapsto\int\psi\,du_t$ for each bounded continuous $\psi$, and $\sup_{0\le t\le T}\int x^2\,du_t<\infty$ for every finite $T\ge0$. Such solutions exist.

For $j\in\mathbb Z$ set $v_j=(2\pi)^{-1}\int_0^{2\pi}v(y)e^{-ijy}\,dy$. For $n\ge1$ put $a_n=\kappa n^2$ and $S_n=|v_n|^2+|v_{-n}|^2$. For every solution in this class the longitudinal variance $V(t)=\int x^2\,du_t-(\int x\,du_t)^2$ satisfies, for all $t\ge0$,

$$
V(t)-V_0-2\kappa t
=2\sum_{n\ge1} S_n\int_0^t\cos(\Omega s)
\int_0^s e^{-a_n(s-r)}\cos(\Omega r)\,dr\,ds.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Variance of a real random variable](../../../../../Probability/moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [The Borel σ-algebra of the space of probability measures](../../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/borel-sigma-algebra-of-the-space-of-probability-measures.md): use the weak topology.
- [Parseval's identity on the circle](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): the Fourier convention is the one with period $2\pi$ and Haar probability.

## Proof depends on

- [Existence of Brownian motion](../../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Coordinates of a product of probability spaces are independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Multidimensional Itô formula and covariation](../../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Martingale property for progressive integrands](../../../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Joint measure of a measure and a kernel](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md)
- [Tonelli's theorem for a measure and a kernel](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md)
- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Fejér's theorem](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fejer.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md): apply on the circle.
- [Coefficient identity for a $C^1$ periodic function](../../../../harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md)
- [Uniform convergence from summable Fourier coefficients](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/uniform-sum-from-summable-fourier-coefficients.md)

## Expansion

- Construct a solution by integrating the shear along circular Brownian motion with independent longitudinal noise.
- Extend the weak equation to tests polynomial in $x$ of degree at most two with smooth angular coefficients.
- Determine the angular marginal, longitudinal mean and mixed moments against $e^{-iny}$, and bound the Fourier coefficients by $\|v''\|_\infty/n^2$ for $n\ne0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021, §6.1.1, (6.1.4) and (6.1.6), printed pp. 209–210 (not read; unverified), for the heat equation and separated modes; §6.1.3(c), printed p. 212 (not read; unverified), for periodic boundary conditions.
- The main result is derived here.
