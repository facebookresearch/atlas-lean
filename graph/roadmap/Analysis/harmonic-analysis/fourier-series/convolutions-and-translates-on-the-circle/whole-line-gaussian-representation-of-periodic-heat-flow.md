# Whole-line Gaussian representation of periodic heat flow

Let $P>0$ and let $f$ be complex-valued and $P$-periodic on $\mathbb R$, with $f\in L^2([-P/2,P/2],dy/P)$. Let $u$ be the periodic heat flow of $f$, defined by the Fourier series in [Periodic heat flow for square-integrable data](periodic-heat-flow-for-square-integrable-data.md). For $t>0$ put $g_t(z)=(2\pi t)^{-1/2}\exp(-z^2/(2t))$. Then for every $x\in\mathbb R$ the periodic lift of the solution satisfies

$$
\begin{aligned}
u(t,x)
 &=\int_{\mathbb R}g_t(x-y)f(y)\,dy \\
 &=\int_{-P/2}^{P/2}\left(\sum_{m\in\mathbb Z}g_t(x-y+mP)\right) f(y)\,dy.
\end{aligned}
$$

## Depends on

- [Periodic heat flow for square-integrable data](periodic-heat-flow-for-square-integrable-data.md)
- [Gaussian solution of the diffusion equation on the line](../../../partial-differential-equations/heat-equation/fick-diffusion/gauss.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Periodic convolution](../periodic-convolution.md)

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../time-frequency-representations/gaussian-fourier-transform.md)

## Expansion

Attach the large-circle limit of the periodic convolution and the decomposition of its whole-line Gaussian integral into periods in Driver, §45.5, p. 966.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 45, §45.5, printed pp. 965–966: the periodic data space on p. 965 and the two Gaussian integral representations in the penultimate display on p. 966.

## Related topics

- [Theta transformation of a Gaussian sum with a linear term](../gaussian-sum-with-linear-term-transformation.md)
- [Poisson summation formula for functions with power decay](../poisson-summation-formula.md)
