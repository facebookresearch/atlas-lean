# Periodic heat flow for square-integrable data

Let $P>0$, and give the circle $\mathbb R/P\mathbb Z$ its normalized arclength measure $dx/P$. For complex initial data $f\in L^2(\mathbb R/P\mathbb Z,dx/P)$, set

$$
\omega_k=\frac{2\pi k}{P},\qquad
\widehat f(k)=\frac1P\int_{-P/2}^{P/2} f(y)e^{-i\omega_k y}\,dy
\quad(k\in\mathbb Z).
$$

For $t>0$ and $x\in\mathbb R/P\mathbb Z$ the two expressions below are equal, and they define a solution $u$ of $\partial_t u=\tfrac12\partial_x^2u$ for $t>0$ whose value at $t=0$, the Fourier series of $f$, is $f$ in $L^2$:

$$
u(t,x)=\sum_{k\in\mathbb Z}\widehat f(k)e^{-t\omega_k^2/2}e^{i\omega_k x}
       =\int_{-P/2}^{P/2} K_P(t,x-y)f(y)\,dy,
$$

where $K_P$ is the circle heat kernel with respect to arclength.

## Depends on

- [Heat kernel on the circle](heat-kernel-on-the-circle.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Periodic convolution](../periodic-convolution.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Convolution of a function with a Fourier character](../fej-r-kernel-and-fej-r-s-theorem/fourier-integral-convolution.md)

- [Fourier series of a square-integrable function converge in L²](../convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Second derivative of a circle Fourier character](second-derivative-of-a-circle-fourier-character.md)
- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md)
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach the positive-time differentiation of the heat-damped Fourier series for $L^2$ data used in Driver, §45.5, p. 966.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, §45.5, printed pp. 965–966: the normalized periodic Hilbert space and Fourier basis on p. 965, followed by the heat equation and the solution in Fourier and convolution form on p. 966.
