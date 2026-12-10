# Every exponential mixture is a coalescence law

This page asks whether every mixture of exponential distributions can occur as the law of a pairwise coalescence time in a structured population. If it can, then inferring a population history includes learning such a mixture.

**Setting.** In the multiple-subpopulation coalescent, the pairwise coalescence time $T$ of two sampled lineages is the time back to their common ancestor, with $T = \infty$ when they never coalesce. A *mixture of $k$ exponentials* is a law $P$ of $T$ with $P(T > t) = \sum_{i=1}^k p_i e^{-\lambda_i t}$ for $t \ge 0$, with weights $p_i > 0$, $p_1 + \dots + p_k = 1$, and rates $\lambda_i$. A *two-period population history* has one structured demography (subpopulation sizes and migration) on $[0, t_0)$ and another after $t_0$.

**Theorem.** For every mixture $P$ of $k$ exponentials with positive rates and every $t_0 > 0$ there is a two-period history with $k$ subpopulations whose coalescence-time law $Q$ satisfies $Q(T > t + t_0 \mid T \ne \infty, T > t_0) = P(T > t)$: any such mixture is realized by some structured population.

So inferring the history from $N$ independent coalescence times (e.g. from many unlinked loci, as in PSMC-type methods) includes the problem of learning a mixture of exponentials.

## Expansion

The structured-coalescent realization uses the fact that the coalescence time in a two-period history is a phase-type distribution whose sub-generator can be chosen with arbitrary positive spectrum.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem thm:equivalence (Section "Reductions between mixtures of exponentials and population history"; proof in Section "Reduction from Mixtures of Exponentials to Population History").
