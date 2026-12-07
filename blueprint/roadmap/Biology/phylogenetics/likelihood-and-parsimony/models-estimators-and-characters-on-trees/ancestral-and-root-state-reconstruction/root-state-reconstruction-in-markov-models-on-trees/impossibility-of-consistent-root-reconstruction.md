# Impossibility of consistent root reconstruction

This page asks how well the root state of a countable-state continuous-time Markov chain on a nested sequence of bounded-height trees can be recovered from the leaf states when the reachable sets of the root states overlap and the trees are not dense near the root.

Let $\{T^k\}_{k\ge1}$ be a nested sequence of rooted trees with edge lengths and common root $\rho$, where $T^k$ has $k$ leaves $\partial T^k$ and is obtained from $T^{k-1}$ by adding a leaf edge. Along the branches a stable, conservative continuous-time Markov chain with countable state space $\mathcal{S}$ and transition matrices $(\mathbf{P}_t)_{t\ge0}$ evolves, started at the root from a distribution $\pi$; the leaf states $X_{\partial T^k}$ are observed. Here $p_{ij}(t)$, the $(i,j)$ entry of $\mathbf{P}_t$, is the probability that the state at time $t$ is $j$ given that it was $i$ at time $0$. The root state is $X_\rho$, and $\mathbb{P}^\pi$ is the law of the chain when $X_\rho$ is drawn from $\pi$. Assume

1. (bounded height) $h^* = \sup_k \max_{x\in\partial T^k}\ell_x < \infty$, where $\ell_x$ is the root-to-$x$ distance;
2. (initial-state identifiability) for every $t\ge0$ the rows of $\mathbf{P}_t$ are pairwise distinct (true, for example, for reversible chains and for uniform chains, including all finite-state chains).

A root estimator is a map $F_k:\mathcal{S}^{\partial T^k}\to\mathcal{S}$. Let $T^k(s)$ be $T^k$ truncated at distance $s$ from the root, and let $\partial T^k(s)$ be its set of leaves. For each state $i\in\mathcal{S}$, let $\mathcal{D}_i=\{j'\in\mathcal{S}: p_{ij'}(t)>0 \text{ for some } t>0\}$ be the set of states reachable from $i$. So for any state $j$, $\mathcal{D}_j=\{j'\in\mathcal{S}: p_{jj'}(t)>0 \text{ for some } t>0\}$ is the set of states reachable from $j$. Write $a\wedge b=\min\{a,b\}$. Consider the two conditions:

- (a) *downstream disjointness*: $\mathcal{D}_i\cap\mathcal{D}_j=\emptyset$ for all states $i\ne j$ with $\pi(i)\wedge\pi(j)>0$;
- (b) the **big bang condition**: $|\partial T^k(s)|\to\infty$ as $k\to\infty$ for every $s>0$.

**Proposition.** Let (a) and (b) be the two conditions above. If neither holds, there is $\epsilon>0$ with $\sup_{F_k}\mathbb{P}^\pi[F_k(X_{\partial T^k})=X_\rho]\le1-\epsilon$ for every $k$, where the supremum is over all root estimators $F_k:\mathcal{S}^{\partial T^k}\to\mathcal{S}$.

## Expansion

1. Without the big bang condition, finitely many lineages pass some depth $s>0$; conditioning on their states at depth $s$ leaves a nondegenerate posterior on the root unless the reachable sets separate the root states.

## Sources

- W.-T. L. Fan, S. Roch, *Necessary and sufficient conditions for consistent root reconstruction in Markov models on trees*, arXiv:1707.05702 (Proposition 1). <https://doi.org/10.48550/arXiv.1707.05702> Published version: Electronic Journal of Probability, Vol. 23 (47), 1-24, 2018.
