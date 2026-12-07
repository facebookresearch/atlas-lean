# Root reconstruction error bound under big bang

This page asks how small the error of root-state reconstruction can be made for a countable-state continuous-time Markov chain on bounded-height trees that are dense near the root. The bound depends on the depth of truncation, the jump rates and the number of lineages.

Let $\{T^k\}_{k\ge1}$ be a nested sequence of rooted trees with edge lengths and common root $\rho$, where $T^k$ has $k$ leaves $\partial T^k$ and is obtained from $T^{k-1}$ by adding a leaf edge. Along the branches a stable, conservative continuous-time Markov chain with countable state space $\mathcal{S}$ and transition matrices $(\mathbf{P}_t)_{t\ge0}$ evolves, started at the root from a distribution $\pi$; the leaf states $X_{\partial T^k}$ are observed. Here $p_{ij}(t)$, the $(i,j)$ entry of $\mathbf{P}_t$, is the probability that the state at time $t$ is $j$ given that it was $i$ at time $0$. The root state is $X_\rho$, and $\mathbb{P}^\pi$ is the law of the chain when $X_\rho$ is drawn from $\pi$. Assume

1. (bounded height) $h^* = \sup_k \max_{x\in\partial T^k}\ell_x < \infty$, where $\ell_x$ is the root-to-$x$ distance;
2. (initial-state identifiability) for every $t\ge0$ the rows of $\mathbf{P}_t$ are pairwise distinct (true, for example, for reversible chains and for uniform chains, including all finite-state chains).

An estimator is a map $F_k:\mathcal{S}^{\partial T^k}\to\mathcal{S}$. Let $T^k(s)$ be $T^k$ truncated at distance $s$ from the root, and let $\partial T^k(s)$ be its set of leaves. The trees satisfy the **big bang condition** if $|\partial T^k(s)|\to\infty$ as $k\to\infty$ for every $s>0$.

Enumerate the states of $\mathcal{S}$ as $1,2,\dots$. The rates of the chain are $q_{ij}=\frac{d}{dt}p_{ij}(t)\big|_{t=0}\ge0$ for $i\ne j$, and $q_i=-q_{ii}=\sum_{j\ne i}q_{ij}$ is the jump rate of state $i$. For probability distributions $\mu_1,\mu_2$ on $\mathcal{S}$, $\|\mu_1-\mu_2\|_{\mathrm{TV}}=\frac12\sum_{\sigma\in\mathcal{S}}|\mu_1(\sigma)-\mu_2(\sigma)|$ is their total-variation distance. The row $\mathbf{P}_{h^*}(i,\cdot)$ is the distribution $(p_{i1}(h^*),p_{i2}(h^*),\dots)$. For $\epsilon>0$, let $n_\epsilon$ be the least integer with $\sum_{i>n_\epsilon}\pi(i)<\epsilon$, let $\Lambda_\epsilon=\{1,\dots,n_\epsilon\}$, let $q^*_\epsilon=\max_{i\in\Lambda_\epsilon}\max(q_i,1)$, and let $\Delta_\epsilon=\min_{i_1\ne i_2\in\Lambda_\epsilon}\|\mathbf{P}_{h^*}(i_1,\cdot)-\mathbf{P}_{h^*}(i_2,\cdot)\|_{\mathrm{TV}}$, which is positive by initial-state identifiability.

**Theorem.** Under the big bang condition, for every $\epsilon>0$ and $k$ there is an estimator $F_k$ such that, for all $s>0$,

$$\mathbb{P}^\pi\bigl[F_k(X_{\partial T^k})\ne X_\rho\bigr] < \epsilon + C_0\,\Delta_\epsilon^{-2}\,q^*_\epsilon\,s + n_\epsilon\exp\bigl(-C_1\,\Delta_\epsilon^2\,|\partial T^k(s)|\bigr),$$

where $C_0,C_1$ are universal constants.

Optimizing over $s$ trades off mutations near the root against the number of nearly independent lineages.

## Expansion

1. Pick one leaf below each of the $m = |\partial T^k(s)|$ points at depth $s$, with the paths below depth $s$ stretched to the common height $h^*$. Mutations above depth $s$ are not ruled out. Instead, a second-moment bound shows that, when the root state is $i$ (with jump rate $q_i$), with probability at least $1-(1-e^{-q_i s})/\delta^2 \ge 1 - q_i s/\delta^2$ the number of depth-$s$ points in state $i$ is within $\delta m$ of $p_{ii}(s)m \ge e^{-q_i s}m$, so all but a fraction of about $q_i s + \delta$ of the lineages carry the root state (Lemma 6). On this event the leaves below those lineages are independent draws from the row $\mathbf{P}_{h^*-s}(i,\cdot)$, and a Hoeffding bound concentrates the empirical frequency of every set of states up to an error probability $\exp(-2\delta^2 m/(1+\delta))$ (Lemma 7); the total-variation separation of the rows of $\mathbf{P}_{h^*}$ then yields the test and the error bound (Proposition 3).

## Sources

- W.-T. L. Fan, S. Roch, *Necessary and sufficient conditions for consistent root reconstruction in Markov models on trees*, arXiv:1707.05702 (Theorem 2). <https://doi.org/10.48550/arXiv.1707.05702> Published version: Electronic Journal of Probability, Vol. 23 (47), 1-24, 2018.
