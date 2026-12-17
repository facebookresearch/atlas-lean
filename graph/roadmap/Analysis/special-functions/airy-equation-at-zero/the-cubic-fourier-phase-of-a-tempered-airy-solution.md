# The cubic Fourier phase of a tempered Airy solution

For the Airy equation $y''=xy$ on the whole real line, Fourier transformation selects a single line of classical profiles. With the convention $\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$ on Schwartz functions, these profiles have cubic Fourier phase

$$\widehat y(\xi)=C\exp(i\xi^3/3),\qquad C\in\mathbb C.$$

Thus the corresponding profiles are the scalar multiples of $(2\pi)^{-1}\int_{\mathbb R}\exp(i(\xi^3/3+x\xi))\,d\xi$, interpreted as an oscillatory integral, not an absolutely convergent one. The other independent classical solution grows superexponentially at $+\infty$ and is not recovered by this Fourier construction.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md): the equation is second order in one spatial variable; take its complex distributional version here.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): the transform on Schwartz tests defines the transform on their continuous dual, the tempered distributions. The angular frequency here is $2\pi$ times the linked frequency.

## Proof depends on

- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md): differentiation in the real variable acts by duality on tests; the pinned Fourier rules below give its transform in frequency space.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): differentiating the cubic phase verifies the first-order frequency solution; passing from that solution to its inverse uses Fourier inversion on tests. The inversion formula is applied to Schwartz tests, not as an absolutely convergent integral of the phase.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=214), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.7, p. 204: Fourier construction of the cubic-phase profile and the growth explanation for why the second independent classical solution is not obtained. The exact classification in the tempered dual is verified separately in the PR description. See §5.2.1, p. 184 and Theorem 5.2.3(iii)–(iv), p. 185, for normalization and signs; §11.2.3, Definition 11.2.5, p. 337, for the transform by duality.
- The mathlib Community, *mathlib4*, [`TemperedDistribution.fourier_apply`, `instFourierPair`, `instFourierPairInv`, `lineDerivOp_fourier_eq`, `fourier_lineDerivOp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L469-L548): transform on the tempered dual, inversion and the two derivative rules in the $2\pi$-frequency convention; not the Airy classification.
