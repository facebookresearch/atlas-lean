# Reactivity in $\ell_1$ is the largest column sum

This page asks how fast the total population of a linear metapopulation can grow at the first instant. It takes the maximum over all nonnegative initial distributions of individuals among the habitat patches, and it counts population size as the total number of individuals.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has state $x=(x_1,\dots,x_n)$, the abundances on the patches, and a real $n\times n$ matrix $A=[a_{ij}]$. Since abundances are nonnegative, total population size is measured by the $\ell_1$ norm $\|x\|_1=\sum_ix_i$. The **reactivity** $\bar\sigma$ is the maximal initial relative growth rate $\frac1{\|x\|}\frac{d\|x\|}{dt}\big|_{t=0}$ over nonzero initial states, with $\|\cdot\|=\|\cdot\|_1$. Let $\lambda_j=\sum_ia_{ij}$ be the initial growth rate of the total population started from one individual on patch $j$.

**Lemma.** For nonnegative states, $\bar\sigma=\max_j\lambda_j$: the largest column sum of $A$.

## Expansion

The $\ell_1$ norm counts individuals, so its reactivity answers the biological question of whether the total population can initially grow. Because $\frac{d}{dt}\mathbf 1^{\mathsf T}x=\mathbf 1^{\mathsf T}Ax=\sum_j\lambda_jx_j$ for $x\ge0$, where $\mathbf 1$ is the vector of ones, the maximum is attained at a single-patch initial state.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 2 (Lemma on $\bar\sigma=\max_j\sum_ia_{ij}$ in the $\ell_1$ norm), <https://doi.org/10.48550/arXiv.2103.09747>.
