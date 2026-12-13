# Supermodular upper bound on infections under edge deletion in the discrete-time networked SIR model

The discrete-time mean-field networked SIR (D-SIR) model on a nonempty set of $n$ nodes evolves the infection and removal probabilities $\mathbf{x}(t), \mathbf{r}(t)$ [step by step](../../step.md), along a [trajectory](../../trajectory.md), by

$$
\mathbf{x}(t+1) = \mathbf{x}(t) + (I - X(t) - R(t))\,B\,\mathbf{x}(t) - D\,\mathbf{x}(t), \qquad \mathbf{r}(t+1) = \mathbf{r}(t) + D\,\mathbf{x}(t),
$$

where $B = (B_{ij})$ holds the infection rates of edges $(j,i)$, from node $j$ to node $i$, $D = \operatorname{diag}(D_i)$ the healing rates, and $X(t) = \operatorname{diag}(\mathbf{x}(t))$, $R(t) = \operatorname{diag}(\mathbf{r}(t))$. Assume the parameters are [feasible](../../is-feasible.md): $B_{ij} \ge 0$ and $\sum_j B_{ij} \le 1$, $0 \le D_i \le 1$, $x_i(0) \ge 0$, $r_i(0) \ge 0$ and $x_i(0) + r_i(0) \le 1$ for all $i, j$. For a set $P$ of deleted edges, let [$B_{-P}$](../../delete-edges.md) set $B_{ij} = 0$ for $(j,i) \in P$, let [$M_{-P} = I - D + (I - X(0) - R(0))B_{-P}$](../../transition-matrix.md), and let $\sigma(P) = \|\mathbf{m}^* - \mathbf{m}(0)\|_1$ be the [number of new infections](../../new-infections.md) of the model with rates $B_{-P}$ started at $(\mathbf{x}(0), \mathbf{r}(0))$, where $\mathbf{m} = \mathbf{x} + \mathbf{r}$ and $m^*_i = \sup_t m_i(t)$. Write $\|\cdot\|_\infty$ for the maximum absolute row sum of a matrix and the maximum absolute entry of a vector.

**Theorem.** Let $Q$ be a set of edges.

1. Suppose $\|M_{-P}\|_\infty < 1$ for all $P \subseteq Q$. Then for every $P \subseteq Q$,

    $$
    \sigma(P) \le \hat\sigma(P) = \mathbf{1}^\top (M_{-P} + D - I)(I - M_{-P})^{-1}\,\mathbf{x}(0),
    $$

    and the [bound](../../infection-bound.md) $\hat\sigma$ is non-increasing and [supermodular on the subsets of $Q$](../../../../../../ComputerScience/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/is-supermodular-on.md): $\hat\sigma(P_2) - \hat\sigma(P_2 \cup \{e\}) \le \hat\sigma(P_1) - \hat\sigma(P_1 \cup \{e\})$ whenever $P_1 \subseteq P_2 \subseteq Q$ and $e \in Q \setminus P_2$.
2. Suppose there is $\epsilon > 0$ with $(1 - x_i(0) - r_i(0)) \sum_j B_{ij} \le D_i - \epsilon$ for all $i$. Then for every set $P$ of edges, $\|M_{-P}\|_\infty \le 1 - \epsilon$, so the hypothesis of item 1 holds for every $Q$; a state $(\mathbf{x}, \mathbf{r})$ is an equilibrium of the model with rates $B_{-P}$ exactly when $\mathbf{x} = 0$; and $\|\mathbf{x}(t)\|_\infty \le (1 - \epsilon)^t \|\mathbf{x}(0)\|_\infty$ for every $t \ge 0$ along the trajectory of that model from $(\mathbf{x}(0), \mathbf{r}(0))$.

## Remarks

The source's claims beyond the statement above. After the norm bound of item 2, Yi, Shan, Paré and Johansson state: "Moreover, under this condition, $\hat{x} = 0$ is the unique equilibrium and the system is exponentially stable." (arXiv:2011.11087v1, Section 5, Theorem 5.3).

On the greedy algorithm built on $\hat\sigma$: "The algorithm takes as input the function $\hat\sigma(P)$, the contact graph $G$, initial states of nodes, a candidate set $Q$, and an integer $k$. The algorithm returns a set $P$ such that $\hat\sigma(\emptyset) - \hat\sigma(P) \ge (1 - 1/e)(\hat\sigma(\emptyset) - \hat\sigma(P^*))$, where $P^*$ is the optimal solution for $\sigma(P)$." (arXiv:2011.11087v1, Section 5, after Theorem 5.1, describing its Algorithm 1).

## Sources

- Yuhao Yi, Liren Shan, Philip E. Paré and Karl H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087, section "Supermodularity for the D-SIR Model" (upper-bound theorem and sufficient condition for exponential stability). <https://doi.org/10.48550/arXiv.2011.11087> Published version: SIAM Journal on Control and Optimization 60 (2022) S246–S273, <https://doi.org/10.1137/20m1377011>.
