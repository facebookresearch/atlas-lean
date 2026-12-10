# Persistence criterion via the random disperser

This page asks when a source–sink metapopulation survives with positive probability. The metapopulation has density-independent reproduction and dispersal on a finite graph of patches. The answer is given in terms of the path of a single individual that follows the dispersal probabilities.

**Model.** Patches $1,\dots,K$ form a weighted directed graph. An individual in patch $i$ has a random number $N_i$ of offspring with mean $m_i$ and $\mathbb E[N_i\log^+N_i] < \infty$ (where $\log^+x = \max(\log x, 0)$). Each offspring independently lands in patch $j$ with probability $d_{ij}$. The numbers $Z^{(i)}_n$ of individuals in patch $i$ at generation $n$ form a multitype Galton–Watson process with mean matrix $A = (m_id_{ij})$. Assume the dispersal chain $D = (d_{ij})$ is irreducible and aperiodic (so $A$ is primitive), and exclude the degenerate case of exactly one offspring a.s. in patch $1$. Let $(X_n)$ be the **random disperser**, the Markov chain with transition matrix $D$, started at $X_0 = 1$. Let $T = \min\{n\ge1 : X_n = 1\}$ be its return time to patch $1$, and let $\mathbb E$ denote expectation over the path of $(X_n)$.

**Theorem.** The metapopulation survives with positive probability if and only if

$$m_1\,\mathbb E\Big[\prod_{i=1}^{T-1}m_{X_i}\Big] > 1.$$

## Expansion

Consider the descendants of an ancestor in patch $1$ who are the first in their lineage to be back in patch $1$. They form a stopping line, and by the branching property their own such descendants are i.i.d. copies. The population of patch-$1$ "returners" is therefore a single-type Galton–Watson process whose mean is $\mathbb E[Y] = \sum_n m_1\,\mathbb E[\mathbf 1_{T=n}\,m_{X_1}\cdots m_{X_{n-1}}]$, a many-to-one formula along the random disperser. Survival of the whole population is equivalent to survival of this embedded process, i.e. to $\mathbb E[Y] > 1$.

## Sources

- Vincent Bansaye, Amaury Lambert, "Past, growth and persistence of source-sink metapopulations", arXiv (2011). Theorem 2.1. <https://doi.org/10.48550/arXiv.1111.2535>. Published version: "New approaches to source–sink metapopulations decoupling demography and dispersal", Theoretical Population Biology 88 (2013), 31–46, <https://doi.org/10.1016/j.tpb.2013.06.003>; the locator above refers to the arXiv version.
