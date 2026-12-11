# The cubic Fourier phase of a tempered Airy solution

The solutions of $y''=xy$ in the space of complex tempered distributions on the whole real line form a one-dimensional vector space. With the convention $\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$ on Schwartz functions, the solutions are precisely the inverse transforms of

$$\widehat y(\xi)=C\exp(i\xi^3/3),\qquad C\in\mathbb C.$$

Thus the corresponding profiles are the scalar multiples of $(2\pi)^{-1}\int_{\mathbb R}\exp(i(\xi^3/3+x\xi))\,d\xi$, interpreted as an oscillatory integral, not an absolutely convergent one. Temperedness is a global restriction, unlike prescribing the two initial data of a classical Airy solution at zero.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md): the equation is second order in one spatial variable; take its complex distributional version here.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the transform on Schwartz tests defines the transform on their continuous dual, the tempered distributions. The angular frequency here is $2\pi$ times the linked frequency.

## Proof depends on

- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md): test the derivative by negating the derivative of the test function, extending by complex linearity. The Fourier differentiation and multiplication rules give $-\xi^2\widehat y-i\partial_\xi\widehat y=0$. Thus $\partial_\xi(e^{-i\xi^3/3}\widehat y)=0$. Both phase multipliers preserve Schwartz tests: each derivative is a polynomial times a bounded phase.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): a Schwartz test of integral zero is the derivative of its primitive from $-\infty$. The primitive is Schwartz since either tail integral decays faster than any inverse power. A tempered distribution with zero derivative therefore annihilates every integral-zero test; subtracting a fixed integral-one test times the integral of the given test shows the distribution is constant. Conversely the displayed phase solves the transformed equation, and Fourier inversion gives all solutions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=214), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.7, p. 204: Fourier construction of the Airy profile and the exclusion of the second independent solution. See §5.2.1, p. 184 and Theorem 5.2.3(iii)–(iv), p. 185, for normalization and signs; §11.2.3, Definition 11.2.5, p. 337, for the transform by duality.
- The mathlib Community, *mathlib4*, [`TemperedDistribution.fourier_apply`, `instFourierPair`, `instFourierPairInv`, `lineDerivOp_fourier_eq`, `fourier_lineDerivOp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L469-L548): transform on the tempered dual, inversion and the two derivative rules in the $2\pi$-frequency convention; not the Airy classification.
