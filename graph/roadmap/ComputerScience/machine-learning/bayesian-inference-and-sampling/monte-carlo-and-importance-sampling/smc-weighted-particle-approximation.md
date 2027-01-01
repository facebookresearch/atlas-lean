# Weighted particle approximation of a sequential Monte Carlo target

At time $1\le n\le p$ of the sequential Monte Carlo sampler, use the $N\ge1$ paths $X_{1:n}^i$ and normalized weights $W_n^i$ after weighting and **before** any resampling at time $n$. Write $\delta_z$ for the probability mass at $z$. The path approximation and the approximation of the target $\pi_n$ on $E$ are respectively

$$
P_n^N=\sum_{i=1}^N W_n^i\delta_{X_{1:n}^i},\qquad
\pi_n^N=\sum_{i=1}^N W_n^i\delta_{X_n^i}.
$$

For a measurable real test $h$ and a measure $\mu$, write $\mu(h)=\int h\,d\mu$ when integrable. For $f:E\to\mathbb R$ measurable and integrable under $\pi_n$, the estimate of $\pi_n(f)$ is $\pi_n^N(f)=\sum_{i=1}^N W_n^i f(X_n^i)$.

## Depends on

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)

## Proof depends on

None.

## Sources

- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §1, (1), §3.1, (10), §3.2.1, (13), and §3.4, (33).
