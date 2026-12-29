# Metropolis–Hastings transition with densities

On a measurable space $E$ with σ-finite measure $\lambda$, let $p:E\to[0,\infty)$
be measurable with positive finite integral. Let $q:E\times E\to[0,\infty)$
be jointly measurable with $\int_E q(x,y)\,\lambda(dy)=1$ for each $x$.
Use the [Metropolis–Hastings acceptance probability for densities](mh-density-acceptance.md)
$\alpha$ for $p,q$, including acceptance with probability one if $p(x)q(x,y)=0$.

From $x\in E$, draw $y$ from $Q(x,dy)=q(x,y)\lambda(dy)$. Given $y$, move to
$y$ with probability $\alpha(x,y)$ and otherwise retain $x$. The transition
assigns each measurable $B\subseteq E$ the value

$$
P(x,B)=\int_B \alpha(x,y)\,Q(x,dy)
 +\delta_x(B)\left(1-\int_E \alpha(x,z)\,Q(x,dz)\right),
$$

where $\delta_x(B)$ is one if $x\in B$ and zero otherwise.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Metropolis–Hastings acceptance probability for densities](mh-density-acceptance.md)
- [Point mass on a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

None.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, [doi:10.1214/154957804100000024](https://doi.org/10.1214/154957804100000024), [arXiv:math/0404033v4](https://arxiv.org/abs/math/0404033v4), §2.1, p. 23 (acceptance and rejection).
- C. Andrieu and G. O. Roberts, *The pseudo-marginal approach for efficient Monte Carlo computations*, Annals of Statistics 37 (2009), 697–725, [doi:10.1214/07-AOS574](https://doi.org/10.1214/07-AOS574), [electronic reprint, arXiv:0903.5480v1](https://arxiv.org/abs/0903.5480v1), §2.2, p. 7, (2.5)–(2.6) (marginal transition and measure ratio).
