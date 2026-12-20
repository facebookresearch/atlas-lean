# Bellman domination for a class of models of a contextual decision process

Let $M^\star$
(the true model) be a model of a contextual decision process with horizon $H$ on contexts
$\mathcal{X}$, whose singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{M}$ be a
finite set of models, each model $M$ with a policy $\pi_M$, any deterministic policy given as an
argument (the source takes $\pi_M$ to be an optimal policy of $M$), and let $\mathcal{F}$ be a set
of functions
$f : \mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$. The
class $\mathcal{F}$ satisfies Bellman domination for $\mathcal{M}$ if $\mathcal{F}$ is symmetric
($f \in \mathcal{F} \Rightarrow -f \in \mathcal{F}$), finite, with $|f| \le 2$ everywhere for
every $f \in \mathcal{F}$, and

$$
\mathcal{E}_B(M, M', h) \le \mathcal{W}(M, M', h; \mathcal{F})
$$

for all $M, M' \in \mathcal{M}$ and every step $h < H$, with the average Bellman error and the
witnessed model misfit taken at $\pi = \pi_M$ and $\pi' = \pi_{M'}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Assumption 2.
