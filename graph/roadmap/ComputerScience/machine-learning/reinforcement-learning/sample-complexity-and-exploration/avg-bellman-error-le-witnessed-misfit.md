# Average Bellman error dominated through the value test function

Let $M^\star$ (the true
model) and $M'$ be models of a contextual decision process with horizon $H$ on a countable set of
contexts $\mathcal{X}$ with measurable singletons and a finite set of actions $\mathcal{A}$, let
$\pi : \mathcal{X} \to \mathcal{A}$ be a deterministic policy and $\pi'$ an optimal policy of
$M'$, and let $h < H$. If the set $\mathcal{F}$ of test
functions contains a function $f$ with $f(x, a, r, x') = r + V_{M'}(x')$ for all contexts
$x, x'$, actions $a$ and rewards $r \in [0, 1]$ (for instance
$(x, a, r, x') \mapsto r + V_{M'}(x')$ itself), then

$$
\mathcal{E}_B \le \mathcal{W}
$$

for the average Bellman error and the witnessed model misfit of $M'$ at $\pi$, $\pi'$ and $h$.
Indeed $\mathcal{E}_B$ is the misfit witnessed by $f$ alone, by the Bellman equations of $M'$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4, the paragraphs after Eq. (4) and after Assumption 2.
