# Conditions for consistent root reconstruction

This page asks when the root state of a countable-state continuous-time Markov chain on a nested sequence of bounded-height trees can be recovered from the leaf states with a success probability that tends to one as the number of leaves grows.

Let $\{T^k\}_{k\ge1}$ be a nested sequence of rooted trees with edge lengths and common root $\rho$, where $T^k$ has $k$ leaves $\partial T^k$ and is obtained from $T^{k-1}$ by adding a leaf edge. Along the branches a stable, conservative continuous-time Markov chain with countable state space $\mathcal{S}$ and transition matrices $(\mathbf{P}_t)_{t\ge0}$ evolves, started at the root from a distribution $\pi$; the leaf states $X_{\partial T^k}$ are observed. Here $p_{ij}(t)$, the $(i,j)$ entry of $\mathbf{P}_t$, is the probability that the state at time $t$ is $j$ given that it was $i$ at time $0$. The root state is $X_\rho$, and $\mathbb{P}^\pi$ is the law of the chain when $X_\rho$ is drawn from $\pi$. Assume

1. (bounded height) $h^* = \sup_k \max_{x\in\partial T^k}\ell_x < \infty$, where $\ell_x$ is the root-to-$x$ distance;
2. (initial-state identifiability) for every $t\ge0$ the rows of $\mathbf{P}_t$ are pairwise distinct (true, for example, for reversible chains and for uniform chains, including all finite-state chains).

A sequence of estimators $F_k:\mathcal{S}^{\partial T^k}\to\mathcal{S}$ is **consistent** if $\mathbb{P}^\pi[F_k(X_{\partial T^k}) = X_\rho]\to1$. Let $T^k(s)$ be $T^k$ truncated at distance $s$ from the root, and let $\partial T^k(s)$ be its set of leaves. The trees satisfy the **big bang condition** if $|\partial T^k(s)|\to\infty$ as $k\to\infty$ for every $s>0$. For each state $i\in\mathcal{S}$, let $\mathcal{D}_i=\{j'\in\mathcal{S}: p_{ij'}(t)>0 \text{ for some } t>0\}$ be the set of states reachable from $i$. So for any state $j$, $\mathcal{D}_j=\{j'\in\mathcal{S}: p_{jj'}(t)>0 \text{ for some } t>0\}$ is the set of states reachable from $j$. Write $a\wedge b=\min\{a,b\}$, so $\pi(i)\wedge\pi(j)>0$ means that both $\pi(i)>0$ and $\pi(j)>0$.

**Theorem.** A consistent sequence of root estimators exists if and only if at least one of the following holds:

- (a) *downstream disjointness*: $\mathcal{D}_i\cap\mathcal{D}_j=\emptyset$ for all $i\ne j$ with $\pi(i)\wedge\pi(j)>0$;
- (b) the trees satisfy the big bang condition.

## Expansion

1. Sufficiency of (a): each leaf state lies in exactly one reachable set $\mathcal{D}_i$ with $\pi(i)>0$, so a single leaf identifies the root.
2. Sufficiency of (b): pick one leaf below each of the $m = |\partial T^k(s)|$ points at depth $s$, with the paths below depth $s$ stretched to the common height $h^*$. Mutations above depth $s$ are not ruled out. Instead, a second-moment bound shows that, when the root state is $i$ (with jump rate $q_i$), with probability at least $1-(1-e^{-q_i s})/\delta^2 \ge 1 - q_i s/\delta^2$ the number of depth-$s$ points in state $i$ is within $\delta m$ of $p_{ii}(s)m \ge e^{-q_i s}m$, so all but a fraction of about $q_i s + \delta$ of the lineages carry the root state (Lemma 6). On this event the leaves below those lineages are independent draws from the row $\mathbf{P}_{h^*-s}(i,\cdot)$, and a Hoeffding bound concentrates the empirical frequency of every set of states up to an error probability $\exp(-2\delta^2 m/(1+\delta))$ (Lemma 7); the total-variation separation of the rows of $\mathbf{P}_{h^*}$ then yields the test and the error bound (Proposition 3).
3. Necessity: without the big bang condition, finitely many lineages pass some depth $s>0$; conditioning on their states at depth $s$ leaves a nondegenerate posterior on the root unless the reachable sets separate the root states.

## Sources

- W.-T. L. Fan, S. Roch, *Necessary and sufficient conditions for consistent root reconstruction in Markov models on trees*, arXiv:1707.05702 (Theorem 1). <https://doi.org/10.48550/arXiv.1707.05702> Published version: Electronic Journal of Probability, Vol. 23 (47), 1-24, 2018.
