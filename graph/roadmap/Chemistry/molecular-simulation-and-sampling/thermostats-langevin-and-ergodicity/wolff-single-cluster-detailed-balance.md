# Detailed Balance of the Wolff Single-Cluster Algorithm

Growing one cluster from a random seed with bond probabilities determined by spin projections on a random direction, then reflecting the whole cluster, satisfies detailed balance for the Boltzmann distribution of ferromagnetic O(n) and Ising models with acceptance probability one.

Let $G = (V,E)$ be a finite graph, $n \ge 1$, $J > 0$, $\beta > 0$, and, in the Ising case $n = 1$, assume $E \neq \emptyset$; and let spins $s = (s_i)_{i\in V}$ take values in the unit sphere $S^{n-1} \subset \mathbb{R}^n$ (for $n = 1$, $S^0 = \{-1,+1\}$, the Ising case). The Boltzmann distribution is

$$
\pi(ds) = \frac{1}{Z}\exp\!\left(\beta J\sum_{\{i,j\}\in E}s_i\cdot s_j\right)\prod_{i\in V}\sigma(ds_i),
$$

with $\sigma$ the uniform probability measure on $S^{n-1}$. For a unit vector $r$ let $R_r s = s - 2(s\cdot r)r$ be reflection across the hyperplane orthogonal to $r$. One Wolff update from $s$: draw $r$ from $\sigma$ and a seed $x$ uniformly from $V$; grow a cluster $C \ni x$ by repeatedly examining each edge $\{i,j\}$ with $i \in C$, $j \notin C$ not yet examined, and adding $j$ with probability

$$
p_r(s_i,s_j) = 1 - \exp\!\Big(\min\{0, -2\beta J\,(r\cdot s_i)(r\cdot s_j)\}\Big);
$$

stop when no unexamined boundary edge remains; then replace $s_k$ by $R_r s_k$ for every $k \in C$, accepting with probability one. Denote by $W(s, ds')$ the resulting Markov kernel.

Then $W$ is reversible with respect to $\pi$, i.e. $\pi(ds)W(s,ds') = \pi(ds')W(s',ds)$. Moreover the chain is $\pi$-irreducible and aperiodic, so $\|W^m(s,\cdot) - \pi\|_{TV} \to 0$ as $m\to\infty$ for $\pi$-almost every $s$, and for every $s$ in the Ising case $n = 1$.

## Context

The Wolff algorithm is the standard single-cluster Monte Carlo method for continuous-spin and Ising models near criticality, with much smaller dynamic exponents than local updates. The embedded-Ising reflection idea generalizes cluster algorithms beyond discrete Potts symmetries.

## Depends on

None.

## Proof depends on

None.

## Expansion

Fix $r$ and a cluster $C$, and let $s' = R_r^C s$ be $s$ reflected on $C$. The probability that the growth from a seed in $C$ produces exactly $C$ factorizes as an interior factor, which depends only on the products $(r\cdot s_i)(r\cdot s_j)$ for edges inside $C$ and is therefore identical for $s$ and $s'$, times the boundary factor $\prod_{\partial C}\exp(\min\{0,-2\beta J a_{ij}\})$ with $a_{ij} = (r\cdot s_i)(r\cdot s_j)$. Since reflection changes $a_{ij}$ to $-a_{ij}$ on boundary edges, and $\min\{0,-x\} - \min\{0,x\} = -x$, the ratio of forward to backward probabilities is $\exp(-2\beta J\sum_{\partial C}a_{ij}) = \pi(s')/\pi(s)$, which is detailed balance; the seed factor $|C|/|V|$ and the law of $r$ are symmetric, and $R_r$ is an involution. Irreducibility uses single-site clusters, which occur with positive probability, together with the fact that any $t \in S^{n-1}$ is $R_r s_i$ for $r$ proportional to $s_i - t$. In the Ising case, aperiodicity uses an edge $\{a,b\}$: from any configuration with $s_a=s_b$, flipping the single-site clusters $\{a\}$ and then $\{b\}$ and then the cluster $\{a,b\}$ returns in three steps with positive probability, while flipping $\{a\}$ twice returns in two. This is the single-cluster analogue of the Swendsen-Wang data-augmentation argument for the embedded Ising model. Prerequisites include reversibility for kernels defined by random growth processes and irreducibility criteria on products of spheres.

## Sources

- [U. Wolff, Collective Monte Carlo updating for spin systems, Phys. Rev. Lett. 62 (1989) 361-364](https://doi.org/10.1103/PhysRevLett.62.361)
