# Finite-sample error bounds for sequential Monte Carlo samplers

The question is how to control the mean square error at fixed time when incremental weights can vanish. Consider measurable spaces $E_0,\ldots,E_T$ with reference measures, target densities $\pi_t=\gamma_t/Z_t$ with $0<Z_t=\int\gamma_t<\infty$, and forward and backward Markov kernels $K_t,L_{t-1}$. For $1\le t\le T$ require the measure $\gamma_t(dy)L_{t-1}(y,dx)$ to have density $0\le w_t(x,y)\le C_t<\infty$ with respect to $\gamma_{t-1}(dx)K_t(x,dy)$, writing $\gamma_t(dy)$ for the unnormalized measure. Fix a version of each $w_t$ that is measurable on all of $E_{t-1}\times E_t$ and satisfies $0\le w_t\le C_t$ everywhere, for instance with $w_t(x,y)=0$ whenever $\gamma_{t-1}(x)=0$: the uniform fallback below can choose a parent where $\gamma_{t-1}$ vanishes, and there the density identity does not fix the next weight.

Start $N\ge1$ independent particles from $\pi_0$ without initial resampling. Propagate them independently given their parents using $K_t$, and weight each pair by $w_t$. Before the next propagation sample parents independently with replacement in proportion to these weights, uniformly if their total is zero. For bounded measurable $f:E_T\to\mathbb R$, let $F_T^N$ be the final weighted average before resampling, set to zero for zero final total weight. At $T=0$ use the initial sample mean.

The target bound to justify for each fixed integer $T\ge0$ is

$$
\mathbb E[(F_T^N-\pi_T(f))^2]\le c_T\|f\|_\infty^2/N,
$$

where $\pi_T(f)=\int f\,d\pi_T$, $\|f\|_\infty=\sup_x|f(x)|$ and $c_T$ should depend only on $T$, the $C_t$ and the ratios $Z_t/Z_{t-1}$. The zero-total rule is part of the question, not a convention in the [Central limit theorem for sequential Monte Carlo particle approximations](smc-multinomial-particle-central-limit.md).

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)

## Proof depends on

- [Variance of the sample mean of i.i.d. samples](../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md)

## Expansion

- Control the resampling, propagation and normalization errors to obtain an explicit $c_T$ and convergence in probability for each fixed test; consistency of self-normalized importance sampling for independent samples does not give the required rate.
- Treat $T=0$ using the variance of the initial sample mean.
- Determine whether the probability of a zero total weight at some step through $T$ is at most $\exp(-\kappa N)$ for a constant $\kappa>0$ independent of $N$, and specify the hypotheses needed.

## Related topics

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md) and [Weighted particle approximation of a sequential Monte Carlo target](smc-weighted-particle-approximation.md): the sampler on a common space with positive weights, a different algorithm.

## Sources

- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §§3.1–3.2.1, (12)–(13), for the sampler and estimate on a common space; §3.4, Proposition 2, (37), for the separate asymptotic result, not these finite-sample bounds.
