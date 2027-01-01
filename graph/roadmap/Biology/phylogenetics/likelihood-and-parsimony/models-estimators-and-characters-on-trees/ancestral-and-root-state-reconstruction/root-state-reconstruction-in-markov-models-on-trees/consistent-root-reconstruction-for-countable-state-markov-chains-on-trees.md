# Consistent root-state reconstruction for countable-state Markov models on trees

Let $\{T^k\}_{k\ge1}$ be a nested sequence of rooted trees with edge lengths and common root $\rho$, where $T^k$ has $k$ leaves $\partial T^k$. Start with one edge and add one leaf edge at a time, attaching at the root, an internal vertex or an interior point of an edge, preserving old distances. Edge lengths are positive; a binary drawing may use zero-length internal edges to represent multifurcations.

Along the branches a stable, conservative continuous-time Markov chain with finite or countably infinite state space $\mathcal{S}$ and stochastic transition matrices $(\mathbf{P}_t)_{t\ge0}$ evolves, started at the root from a distribution $\pi$; daughter branches evolve independently given their parent state. The leaf states $X_{\partial T^k}$ are observed. Assume

1. (bounded height) $h^* = \sup_k \max_{x\in\partial T^k}\ell_x < \infty$, where $\ell_x$ is the root-to-$x$ distance;
2. (initial-state identifiability) for every $t\ge0$ the rows of $\mathbf{P}_t$ are pairwise distinct.

A sequence of estimators $F_k:\mathcal{S}^{\partial T^k}\to\mathcal{S}$ is **consistent** if $\mathbb{P}^\pi[F_k(X_{\partial T^k}) = X_\rho]\to1$. Let $T^k(s)$ be $T^k$ truncated at distance $s$ from the root, retaining leaves nearer the root and counting a branch point exactly on the cut as one leaf. The trees satisfy the **big bang condition** if $|\partial T^k(s)|\to\infty$ as $k\to\infty$ for every $s>0$. Let $\mathcal{D}_i=\{j: p_{ij}(t)>0 \text{ for some } t>0\}$ be the set of states reachable from $i$, where $p_{ij}(t)$ is entry $(i,j)$ of $\mathbf{P}_t$.

**Theorem.** A consistent sequence of root estimators exists if and only if at least one of the following holds:

- (a) *downstream disjointness*: $\mathcal{D}_i\cap\mathcal{D}_j=\emptyset$ for all $i\ne j$ with $\pi(i)\wedge\pi(j)>0$;
- (b) the trees satisfy the big bang condition.

If neither holds, there is $\epsilon>0$ with $\sup_{F_k}\mathbb{P}^\pi[F_k(X_{\partial T^k})=X_\rho]\le1-\epsilon$ for every $k$.

**Quantitative bound.** Under the big bang condition, for every $\epsilon>0$ and $k$ there is an estimator $F_k$ such that, for all $s>0$,

$$\mathbb{P}^\pi\bigl[F_k(X_{\partial T^k})\ne X_\rho\bigr] < \epsilon + C_0\,\Delta_\epsilon^{-2}\,q^*_\epsilon\,s + n_\epsilon\exp\bigl(-C_1\,\Delta_\epsilon^2\,|\partial T^k(s)|\bigr),$$

where $C_0,C_1$ are universal positive constants. Enumerate the states starting at $1$ and write $q_{ij}=p'_{ij}(0+)$ for the generator entries, with finite jump rates $q_i=-q_{ii}=\sum_{j\ne i}q_{ij}$. Let $n_\epsilon$ be the least positive integer with $\sum_{i>n_\epsilon}\pi(i)<\epsilon$, $\Lambda_\epsilon=\{1,\dots,n_\epsilon\}$ and $q^*_\epsilon=\max_{i\in\Lambda_\epsilon}\max(q_i,1)$. The separation is

$$\Delta_\epsilon=\min_{i_1\ne i_2\in\Lambda_\epsilon}\|\mathbf{P}_{h^*}(i_1,\cdot)-\mathbf{P}_{h^*}(i_2,\cdot)\|_{\mathrm{TV}}>0,$$

where total variation distance is the supremum of absolute probability differences over events. For $n_\epsilon=1$ take $\Delta_\epsilon=1$.

## Remarks

The source's claims beyond the statement above.

Fan and Roch give reversible chains and uniform chains, including finite-state chains, as examples with initial-state identifiability. They present the criterion as answering a question of Gascuel and Steel and applying to ancestral sequence reconstruction under the TKF91 insertion-deletion model (not read; unverified).

## Sources

- W.-T. L. Fan, S. Roch, *Necessary and sufficient conditions for consistent root reconstruction in Markov models on trees*, arXiv:1707.05702 (Theorem 1, Theorem 2 and Proposition 1). <https://doi.org/10.48550/arXiv.1707.05702> Published version: Electronic Journal of Probability, Vol. 23 (47), 1-24, 2018.
