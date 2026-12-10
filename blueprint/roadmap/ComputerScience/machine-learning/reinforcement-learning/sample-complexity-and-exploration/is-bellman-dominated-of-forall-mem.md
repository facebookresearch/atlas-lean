# Bellman domination from the value test functions

Let $M^\star$ (the true model) be a
model of a contextual decision process with horizon $H$ on a countable set of contexts
$\mathcal{X}$ with measurable singletons and a finite set of actions $\mathcal{A}$, and let
$\mathcal{M}$ be a finite set of models in which each model $M$ uses an optimal policy $\pi_M$
of $M$. Let $\mathcal{F}$ be a symmetric finite set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$ with
$|f| \le 2$ for every $f \in \mathcal{F}$. If, for every $M \in \mathcal{M}$, $\mathcal{F}$
contains a function equal to $r + V_M(x')$ at every $(x, a, r, x')$ with reward $r \in [0, 1]$,
then $\mathcal{F}$ satisfies Bellman domination for $\mathcal{M}$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 4, the paragraph after Assumption 2 and footnote 9.
