# Hobolth-Siri-Jegousse-Bladt phase-type representation of coalescent tree functionals

The time to the most recent common ancestor and the total branch length of Kingman's and of $\Lambda$-coalescents are phase-type distributed, and the number of segregating sites is discrete phase-type.

Let $n \ge 2$ and let $(N_t)$ be the block-counting process of a $\Lambda$-coalescent started from $n$ blocks, a Markov chain on $\{n,\dots,1\}$ with absorbing state $1$; let $S$ be its sub-intensity matrix on the transient states $\{n,\dots,2\}$ and $\pi = e_n$. Let $L = \int_0^{\tau} N_t\,dt$ be the total branch length, where $\tau$ is the absorption time, and let $K$ be the number of mutations when mutations fall on branches at rate $\lambda = \theta/2 \gt 0$. Assume $\Lambda$ is a nonzero finite measure, so that every transient state is left at a positive rate, $S$ is invertible and $\tau \lt \infty$ almost surely.

**Theorem (Hobolth, Siri-Jégousse and Bladt, 2019).** The time $\tau$ is phase-type $\mathrm{PH}(\pi, S)$ and $L$ is phase-type $\mathrm{PH}(\pi, \Delta^{-1}S)$ with $\Delta = \operatorname{diag}(j)_{j=n}^{2}$. Moreover, with $P = (I - \lambda^{-1}\Delta^{-1}S)^{-1}$ and $p = \mathbf 1 - P\mathbf 1$, for every $k \ge 0$

$$
P(\tau \gt t) = \pi e^{St}\mathbf 1, \qquad P(K = k) = \pi P^{k} p.
$$

Hence all moments, Laplace transforms and distribution functions of these quantities are given by matrix formulas in terms of $S$.

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [Total branch length of a coalescent genealogy](../../kingman-s-coalescent-and-watterson-s-estimator/total-length.md)

## Proof depends on

- [Kolmogorov forward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md)
- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-type distributions, reward transformations and the block-counting chain as the underlying Markov jump process.
2. Identification of $\tau$ and of $L$ (reward $j$ in state $j$) as phase-type absorption times.
3. Mixed Poisson representation of the mutation count and its discrete phase-type law.

## Sources

- [Hobolth, Siri-Jégousse and Bladt, *Phase-type distributions in population genetics*, Theoretical Population Biology (2019)](https://doi.org/10.1016/j.tpb.2019.02.001)
