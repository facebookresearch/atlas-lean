# Variance of an ancestry fraction as a double covariance integral

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md) with recombination-exposure parameter $T>0$ per Morgan and ancestry proportion $0\le\alpha\le1$, fix a chromosome length $L>0$ Morgans. Let $I_x$ be the ancestry indicator at position $x$ (label $1$ is ancestry $A$), and let $X=L^{-1}\int_0^L I_x\,dx$ be the chromosome ancestry fraction. Then its [expectation](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) satisfies $\mathbb E[X]=\alpha$, and its variance $\operatorname{Var}(X) = \mathbb E[(X - \mathbb E[X])^2]$ and pointwise covariance $\operatorname{Cov}(I_x, I_y) = \mathbb E[(I_x - \mathbb E[I_x])(I_y - \mathbb E[I_y])]$ satisfy

$$\operatorname{Var}(X)=L^{-2}\int_0^L\int_0^L\operatorname{Cov}(I_x,I_y)\,dx\,dy=\alpha(1-\alpha)L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\,dx\,dy.$$

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Covariance as an integral of centred real variables](../../../Probability/moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)

## Proof depends on

- [Transition function of the two-state chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-sticky-equal-input-kernel-on-a-finite-state/ctmc-transition-two-state-rate.md)
- [Covariance under the sticky kernel](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-sticky-equal-input-kernel-on-a-finite-state/covariance-sticky-kernel.md)
- [Mean of an affine image](../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/integral-const-mul-add-const.md)
- [Variance of an affine image](../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md)
- [Variance of the integral of a bounded process](../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/variance-integral.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Expansion

- Boundedness and joint measurability of the ancestry indicator $(\omega,x)\mapsto I_x(\omega)$ on $\Omega\times[0,L]$.
- Validity of the interchange of expectation and the double integral before Equation (A15).
- Pointwise mean $\mathbb E[I_x]=\alpha$ and covariance $\operatorname{Cov}(I_x,I_y)=\alpha(1-\alpha)e^{-T|x-y|}$ for $x,y\in[0,L]$.

## Remarks

Gravel writes the model as a two-state Markov chain with switching rates $q_1$ and $q_2$; in the Poisson-relabeling model used here the total switching rate $q_1+q_2$ is $T$ per Morgan and Gravel's $\alpha_k$ is $\alpha$. Gravel's own identification $q_1+q_2=T-2$, with $T$ a number of generations, is a different parameterization, which this page does not use.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, Appendix 3, “Ancestry variance under a Markov model of ancestry”, Equations (A15) and (A16).
