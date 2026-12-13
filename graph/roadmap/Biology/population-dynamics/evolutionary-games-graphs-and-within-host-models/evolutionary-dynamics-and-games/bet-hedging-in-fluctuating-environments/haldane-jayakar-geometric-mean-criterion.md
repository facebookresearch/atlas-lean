# Haldane–Jayakar geometric mean fitness criterion

This node covers J. B. S. Haldane and S. D. Jayakar's theorem (1963) giving necessary and sufficient conditions for a protected polymorphism at a biallelic autosomal locus under temporally varying diploid viability selection. Suppose in generation $t$ the relative fitnesses of genotypes $AA, Aa, aa$ are $W_t, 1, w_t > 0$ (normalized to the heterozygote), recurring periodically with period $T$. Then allele $A$ is protected against loss when rare if and only if the geometric mean fitness of $aa$ is less than $1$, and allele $a$ is protected if and only if the geometric mean fitness of $AA$ is less than $1$:

$$
\left(\prod_{t=1}^T W_t\right)^{1/T} < 1 \qquad \text{and} \qquad \left(\prod_{t=1}^T w_t\right)^{1/T} < 1
$$

In particular, polymorphism can be maintained stably even if the arithmetic mean fitness of the heterozygote is smaller than that of both homozygotes and overdominance never occurs in any single generation. For random fitnesses that form an i.i.d. or stationary ergodic sequence, the corresponding boundary criterion is the subject of [Karlin–Liberman stochastic local stability](karlin-liberman-stochastic-local-stability.md).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Time-inhomogeneous discrete diploid selection recursion $p_{t+1} = p_t (W_t p_t + 1 - p_t) / (W_t p_t^2 + 2 p_t(1-p_t) + w_t(1-p_t)^2)$ and definition of boundary protection of an allele.
2. Proof of the exact periodic Haldane–Jayakar criterion via the boundary multipliers $\prod_{t=1}^T w_t^{-1}$ and $\prod_{t=1}^T W_t^{-1}$.
3. Extension to complete dominance (where the harmonic-mean / arithmetic-mean asymmetry arises); random environments are covered by [Karlin–Liberman stochastic local stability](karlin-liberman-stochastic-local-stability.md).

## Sources

- J. B. S. Haldane and S. D. Jayakar, "Polymorphism due to selection of varying direction", *Journal of Genetics* 58 (1963), 237–242.
- T. Nagylaki, *Introduction to Theoretical Population Genetics*, Biomathematics, Vol. 21, Springer-Verlag, Berlin, 1992, Chapter 4.
