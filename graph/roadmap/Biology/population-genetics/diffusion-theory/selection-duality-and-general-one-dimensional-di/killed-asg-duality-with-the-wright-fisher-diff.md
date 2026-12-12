# Duality of the Wright–Fisher diffusion with the killed ancestral selection graph

Let $\sigma, \vartheta \ge 0$, $\nu_0, \nu_1 \in [0, 1]$ with $\nu_0 + \nu_1 = 1$, and

$$G_X f(x) = \tfrac12 x(1 - x) f''(x) + \bigl(\sigma x(1 - x) - \vartheta\nu_1 x + \vartheta\nu_0 (1 - x)\bigr) f'(x),$$

the [generator of the Wright–Fisher diffusion with selection and mutation](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md) with $\alpha = \sigma$, $\theta_1 = 2\vartheta\nu_0$ and $\theta_2 = 2\vartheta\nu_1$, where $x$ is the frequency of the beneficial type $0$. Let $x \in [0, 1]$ and let $X$ be a [solution of the martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md) with the same $\alpha$, $\theta_1$, $\theta_2$ (continuous paths in $[0, 1]$, twice continuously differentiable test functions on $\mathbb{R}$), under a probability measure $\mu$, with $X_0 = x$ almost surely. Let $R$ be the line-counting process of the [killed ancestral selection graph](killed-ancestral-selection-graph.md) with the same $\sigma$, $\vartheta$, $\nu_0$, $\nu_1$, started at $R_0 = n \in \{0, 1, 2, \dots\}$. Then for every $t \ge 0$

$$\mathbb{E}_\mu\bigl[(1 - X_t)^n\bigr] = \mathbb{E}_n\bigl[(1 - x)^{R_t}\bigr], \qquad (1 - x)^{\Delta} := 0,$$

with $0^0 = 1$. The two sides may live on different probability spaces.

## Depends on

- [Generator of the Wright–Fisher diffusion with selection and mutation](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)
- [Martingale problem for the Wright-Fisher diffusion with selection and two-way mutation](../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Killed ancestral selection graph](killed-ancestral-selection-graph.md)

## Proof depends on

- [The selection–mutation generator adds the two drifts](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-eq.md)
- [Selection duality in operator form](generator-one-sub-pow-eq-asg-generator.md)

## Proof sketch

Put $H(y, k) = (1 - y)^k$ and $H(y, \Delta) = 0$, and let $G_R$ be the generator of $R$. Baake and Wakolbinger check $G_X H(\cdot, k)(y) = G_R H(y, \cdot)(k)$ term by term: neutral reproduction against coalescence and selection against branching, which together are the [selection duality](generator-one-sub-pow-eq-asg-generator.md), and the two mutation terms against pruning and killing, $-\vartheta\nu_1 y\, \partial_y (1 - y)^k = k\vartheta\nu_1\bigl((1 - y)^{k-1} - (1 - y)^k\bigr)$ and $\vartheta\nu_0 (1 - y)\, \partial_y (1 - y)^k = -k\vartheta\nu_0 (1 - y)^k$. They pass to the semigroups by the duality theorem for generators (Liggett, Theorem 3.42, as they cite it). For a solution of the martingale problem the passage can be made directly. The martingale property for the polynomials $(1 - y)^k$ shows that $u_k(t) = \mathbb{E}_\mu[(1 - X_t)^k]$, with $u_\Delta = 0$, solves $u_k' = (G_R u)(k)$, $u_k(0) = (1 - x)^k$. For $V(k) = k$ and $V(\Delta) = 0$, $G_R V \le \sigma V$, so the chain stopped on reaching a level $M > n$ satisfies $\mathbb{P}_n(\tau_M \le T) \le n e^{\sigma T}/M$, which also shows that $R$ does not explode, so that $R_t$ is defined for every $t$. Dynkin's formula for the finite stopped chain and the function $(s, k) \mapsto u_k(T - s)$ gives $u_n(T) = \mathbb{E}_n[u_{R_{T \wedge \tau_M}}(T - T \wedge \tau_M)]$, which differs from $\mathbb{E}_n[(1 - x)^{R_T}]$ by at most $\mathbb{P}_n(\tau_M \le T)$; letting $M \to \infty$ gives the identity.

## Remarks

The left side is the probability that $n$ individuals sampled at time $t$ from a population with type-$0$ frequency $X_t$ all have type $1$. The right side runs the killed graph from $n$ lines for backward time $t$ and gives each of its $R_t$ lines type $0$ with probability $x$, independently: all sampled individuals have type $1$ exactly when the graph has not been killed and all $R_t$ lines have type $1$. Without mutation, $\vartheta = 0$, the statement is the [selection duality for every solution of the Wright–Fisher martingale problem](process-level-selection-duality-with-the-asg-lin.md), whose proof the direct passage above follows. Without selection, $\sigma = 0$, it is the [moment duality with two-way mutation](../wright-fisher-diffusion-with-mutation/moment-duality-with-mutation-killed-absorbed-blo.md) applied to $1 - X$, which solves the martingale problem with $\theta_1$ and $\theta_2$ exchanged, so that $x$ is replaced by $1 - x$.

## Sources

- E. Baake and A. Wakolbinger, *Lines of descent under selection*, J. Stat. Phys. 172 (2018), 156–174, <https://doi.org/10.1007/s10955-017-1921-9>, Section 4, Proposition 1, (7), its interpretation and its proof by the generator relation (9), with $G_X$ and $G_R$ written out. Section, proposition, equation and page numbers as in the preprint arXiv:1710.08209v1, pp. 10–11, which was read.
