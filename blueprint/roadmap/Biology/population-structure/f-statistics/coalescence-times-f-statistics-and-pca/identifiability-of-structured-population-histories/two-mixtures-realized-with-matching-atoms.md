# Two mixtures realized with matching atoms

This page asks whether two different mixtures of exponentials can be planted in two population histories. The histories have different numbers of subpopulations, but they agree on the probability of coalescing at one fixed time and on the probability of never coalescing.

**Setting.** In the multiple-subpopulation coalescent, the pairwise coalescence time $T$ of two sampled lineages is the time back to their common ancestor, with $T = \infty$ when they never coalesce. A *mixture of $k$ exponentials* is a law of $T$ with tail $\sum_{i=1}^k p_i e^{-\lambda_i t}$ for $t \ge 0$, with weights $p_i > 0$ summing to $1$ and positive rates $\lambda_i$. A *two-period population history* has one structured demography (subpopulation sizes and migration) on $[0, t_0)$ and another after $t_0$. A history with coalescence-time law $R$ *realizes $P$ after $t_0$* when $R(T > t + t_0 \mid T \ne \infty, T > t_0) = P(T > t)$ for all $t \ge 0$. The *atoms* $\{T = t_0\}$ and $\{T = \infty\}$ are the events that $T$ equals $t_0$ and that the two lineages never coalesce.

**Theorem.** Given any two mixtures $P$ (with $k$ components) and $Q$ (with $\ell$), each with positive rates, for small $t_0$ there are distinct two-period histories with $k+2$ and $\ell+2$ subpopulations that realize $P$ and $Q$ after $t_0$ and agree on the atoms $\{T = t_0\}$ and $\{T = \infty\}$.

Thus, when $k$ differs from $\ell$, the number of subpopulations is not identifiable from the probabilities of $T = t_0$ and $T = \infty$ alone.

## Expansion

The structured-coalescent realization uses the fact that the coalescence time in a two-period history is a phase-type distribution whose sub-generator can be chosen with arbitrary positive spectrum.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem thm:pop-reduction (Section "Reductions between mixtures of exponentials and population history").
