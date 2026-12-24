# Continuum ARG with homogeneous recombination: finite-locus marginals and two-point law

Consider the [marked whole-chromosome ancestral recombination graph](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md) on $[0, 1)$ with recombination intensity $\rho\, dx$, $\rho \ge 0$. For loci $0 \le x_1 < \cdots < x_k < 1$, project the graph to these loci and apply the reduction map. The result has the law of the reduced [coalescent with recombination on $k$ loci](coalescent-with-recombination-ancestral-material.md) with breakpoint rates

$$\rho_i = \rho\, (x_{i+1} - x_i), \qquad 1 \le i < k.$$

The cut is half-open, and the intensity has no atoms, so no breakpoint is counted twice.

In particular, for $n = 2$ the pair $(T_x, T_y)$ of coalescence times at two loci has the two-locus law with recombination rate $\rho\, \lvert x - y \rvert$, so $\operatorname{Cov}(T_x, T_y) = f(\rho \lvert x - y \rvert)$ with $f(r) = (r + 18)/(r^2 + 13 r + 18)$, as in [the covariance of the coalescence times](covariance-coalescence-times.md).

General recombination measures are a separate target: [the continuum ARG with a general recombination measure](continuum-arg-with-a-general-finite-recombinatio.md).

## Depends on

- [Marked whole-chromosome ARG on [0,1) with homogeneous recombination: construction](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/marked-whole-chromosome-arg-on-0-1-with-homogene.md)
- [The unreduced finite-locus ARG and the reduction map](marked-whole-chromosome-unreduced-finite-locus-a.md)
- [Coalescent with recombination: ancestral-material state space and generator](coalescent-with-recombination-ancestral-material.md)
- [Rate matrix of the two-locus coalescent](two-locus-rate.md)
- [Covariance of the coalescence times, path form](covariance-coalescence-times.md)

## Proof depends on

- [Finitely many breakpoints and a jointly measurable local-tree field](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/finitely-many-breakpoints-and-a-jointly-measurab.md)
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Two-locus ancestral process for $n$ sequences](two-locus-ancestral-process-for-n-sequences.md)

## Expansion

1. Measurability of the projection to the marks at $x_1, \ldots, x_k$ followed by the reduction map.
2. The Markov property of the reduced projection and equality of its generator with that of the reduced finite-locus process.
3. For $n = 2$, identification of $T_x$ and $T_y$ with the hitting times of the two coalescence sets on the projected path. The two-point covariance is $f(\rho \lvert x - y \rvert)$.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (the ancestral recombination graph).
- C. Wiuf and J. Hein, Recombination as a point process along sequences, *Theor. Popul. Biol.* 55 (1999), 248–259, <https://pubmed.ncbi.nlm.nih.gov/10366550/> (local trees along the sequence).
