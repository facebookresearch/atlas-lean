# Variance of an ancestry fraction as a double covariance integral

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md) with recombination-exposure parameter $T>0$ per Morgan and ancestry proportion $0\le\alpha\le1$, fix a chromosome length $L>0$ Morgans. Let $I_x$ be the ancestry indicator at position $x$ (label $1$ is ancestry $A$), and let $X=L^{-1}\int_0^L I_x\,dx$ be the chromosome ancestry fraction. Then its [expectation](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) satisfies $\mathbb E[X]=\alpha$, and its variance $\operatorname{Var}(X) = \mathbb E[(X - \mathbb E[X])^2]$ and pointwise covariance $\operatorname{Cov}(I_x, I_y) = \mathbb E[(I_x - \mathbb E[I_x])(I_y - \mathbb E[I_y])]$ satisfy

$$\operatorname{Var}(X)=L^{-2}\int_0^L\int_0^L\operatorname{Cov}(I_x,I_y)\,dx\,dy=\alpha(1-\alpha)L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\,dx\,dy.$$

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Variance of the integral of a bounded process](../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/variance-integral.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Expansion

- Find a source for the boundedness and joint [measurability](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) of the ancestry-indicator process $(I_x)_{0\le x\le L}$ on $\Omega \times [0, L]$, which the interchange of expectation and integrals before Equation (A15) needs.

## Remarks

Gravel writes the model as a two-state Markov chain with switching rates $q_1$ and $q_2$; in the Poisson-relabeling model used here the total switching rate $q_1+q_2$ is $T$ per Morgan and Gravel's $\alpha_k$ is $\alpha$. Gravel's own identification $q_1+q_2=T-2$, with $T$ a number of generations, is a different parameterization, which this page does not use.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, Appendix 3, “Ancestry variance under a Markov model of ancestry”, Equations (A15) and (A16).
