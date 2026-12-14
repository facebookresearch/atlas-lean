# Variance of an ancestry fraction as a double covariance integral

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md) with recombination-exposure parameter $T>0$ per Morgan and ancestry proportion $0\le\alpha\le1$, fix a chromosome length $L>0$ Morgans. Let $I_x$ be the ancestry indicator at position $x$ (label $1$ is ancestry $A$), and let $X=L^{-1}\int_0^L I_x\,dx$ be the chromosome ancestry fraction. Then its [expectation](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) satisfies

$$\mathbb E[X]=\alpha$$

and

$$\operatorname{Var}(X)=L^{-2}\int_0^L\int_0^L\operatorname{Cov}(I_x,I_y)\,dx\,dy=\alpha(1-\alpha)L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\,dx\,dy.$$

Equivalently,

$$\operatorname{Var}(X)=2\alpha(1-\alpha)L^{-2}\int_0^L (L-d)e^{-Td}\,dd.$$

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Variance of the integral of a bounded process](../../../Probability/moments/covariance-of-random-variables/variance-integral.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- Symmetry of $|x-y|$ on $[0,L]^2$.

## Expansion

Prove the process $(I_x)_{0\le x\le L}$ is bounded and jointly measurable, so Fubini applies. Establish $\mathbb E[X]=\alpha$ by swapping expectation and integration. Establish the double-integral covariance formula by expanding $\mathbb E[X^2]-\mathbb E[X]^2$. Establish the exponential form from the model covariance. Establish the single-integral form by symmetry in $x$ and $y$.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Appendix 3, Ancestry variance under a Markov model of ancestry, double-integral covariance equation.
