# May–Anderson HIV reproduction number with variance in partner change

For a sexually transmitted infection spreading through a population with heterogeneous rates of partner change and activity-proportionate mixing, the reproduction number is $\beta D(m+\sigma^2/m)$, where $m$ and $\sigma^2$ are the mean and variance of partner-change rates.

Let individuals acquire new partners at rates $c$ distributed with probability density or mass $p(c)$ on $(0,\infty)$, mean $m>0$ and variance $\sigma^2<\infty$, let partners be chosen with probability proportional to their activity $c$, and let $\beta\in(0,1]$ be the transmission probability per partnership and $D>0$ the mean duration of infectiousness.

**Theorem (May and Anderson, 1987).** Under the hypotheses above, the next-generation operator has rank one and spectral radius

$$
R_0=\beta D\Bigl(m+\frac{\sigma^2}{m}\Bigr),
$$

so heterogeneity in partner-change rates raises $R_0$ above the value $\beta Dm$ obtained from the mean alone, and high-activity core groups can sustain transmission even when $\beta Dm<1$.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Perron eigenvector of a nonnegative matrix](../../../../Analysis/numerical-analysis/stationary-iterative-methods/regular-splittings-and-m-matrices/perron-eigenvector-of-a-nonnegative-matrix.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Activity-structured model with proportionate mixing.
2. Rank-one next-generation operator and its spectral radius.
3. Evaluation as $\beta D\,\mathbb{E}[c^2]/\mathbb{E}[c]$ and consequences for core groups.

## Sources

- [R. M. May and R. M. Anderson, *Transmission dynamics of HIV infection*, Nature 326 (1987), 137-142](https://doi.org/10.1038/326137a0)
- [R. M. Anderson, G. F. Medley, R. M. May and A. M. Johnson, *A Preliminary Study of the Transmission Dynamics of the Human Immunodeficiency Virus (HIV), the Causative Agent of AIDS*, IMA Journal of Mathematics Applied in Medicine and Biology 3 (1986), 229-263](https://doi.org/10.1093/imammb/3.4.229)
