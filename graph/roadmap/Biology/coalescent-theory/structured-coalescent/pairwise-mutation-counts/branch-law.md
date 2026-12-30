# From two marked branches to the conditional law of the pair count

Let $G$ be a measurable genealogy on a probability space with measure
$P$, taking values in a measurable space $S$. The two branches separating
a sampled pair each have length $T=\tau(G)$, where
$\tau:S\to[0,\infty)$ is measurable. Fix $\theta\ge 0$. Given $G=g$,
let the mutation counts $N_1,N_2$ be independent, each with law
$\operatorname{Poisson}(\theta\tau(g)/2)$. Each event affects a distinct
site, so the number of differences is $D=N_1+N_2$.

Throughout, a conditional law $L$ of $Y$ given $X$ means that $(X,Y)$
is almost everywhere measurable with joint law $P_X\otimes L$, the
composition-product of the law of $X$ and $L$. In the hypothesis,
$Y=(N_1,N_2)$ and $L(g)$ is the product of the two Poisson laws.

Writing $K(t)=\operatorname{Poisson}(\theta t)$, the conditional laws of
$D$ given $G$ and given $T$ are respectively

$$
g\longmapsto K(\tau(g)),\qquad t\longmapsto K(t).
$$

Moreover, $D$ and $G$ are independent if and only if $\theta=0$ or $T$
is almost surely constant. Independence means their joint law is the
product of their marginal laws.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Conditional law specified by the joint measure](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-law-by-joint-measure.md)
- [Infinite-sites mutation on a finite genealogy](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)
- [Poisson kernel](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-kernel.md)

## Proof depends on

- [Conditional law of a sum of Poisson branch counts](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/has-cond-distrib-sum-of-branch-mutation.md)
- [Conditioning on a statistic through which the kernel factors](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditioning-through-a-statistic.md)
- [Almost-everywhere uniqueness of conditional kernels](../../../../Probability/kernels/almost-everywhere-uniqueness-of-conditional-kern/conditional-kernels-agree-off-a-marginal-null-se.md)
- [The Poisson law determines its mean](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-injective.md)

## Expansion

Separate the sum law given the genealogy from the law given only the
coalescence time. The independence criterion concerns the genealogy and
the total, not the two counts conditional on the genealogy. No moment
assumption on $T$ is needed for these claims.

## Sources

- The two conditional laws and the independence criterion are derived here. The marking convention is `branchMutationKernel` in `Domains.Biology.PopulationGenetics.Coalescent.Mutation`, with two branches and rate $\theta/2$ per branch.
