# Average Bellman error in a contextual decision process

Let $M^\star$ (the true model)
and $M'$ be models of a contextual decision process on contexts $\mathcal{X}$, whose singletons
are measurable, and actions
$\mathcal{A}$, let $\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies and $h \in
\mathbb{N}$. The average Bellman error of the optimal action value $Q_{M'}$ of $M'$ is

$$
\mathcal{E}_B = \mathbb{E}\big[ Q_{M'}(x_h, a_h) - r_h - Q_{M'}(x_{h+1}, a_{h+1}) \big],
$$

where $x_h$ is the context reached by running $\pi$ for $h$ steps in $M^\star$ from its initial
distribution, $a_h = \pi'(x_h)$, $(r_h, x_{h+1}) \sim M^\star_{x_h, a_h}$ draws
$r_h \sim R^\star(x_h, a_h)$ and $x_{h+1} \sim P^\star_{x_h, a_h}$ independently, and
$a_{h+1} = \pi'(x_{h+1})$. The expectations are Bochner integrals. For models $M$ and $M'$ with
optimal policies $\pi_M$ and $\pi_{M'}$, $\mathcal{E}_B(M, M', h)$ is the value at $\pi = \pi_M$
and $\pi' = \pi_{M'}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Eq. (4), extended to models through $Q_{M'}$, where step $h$ is numbered $h + 1$.
