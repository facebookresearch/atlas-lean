# Under Bellman domination the witness rank is a minimum over a nonempty set

Let
$M^\star$ (the true model) be a model of a contextual decision process with horizon $H$ on
contexts whose singletons are measurable, let $\mathcal{M}$ be a finite set of models, each model
$M$ with a policy $\pi_M$, and let the set
$\mathcal{F}$ of test functions satisfy Bellman domination for $\mathcal{M}$. Let $h < H$,
$\kappa \in [0, 1]$ and $\beta \in \mathbb{R}$. Then every witnessed model misfit
$\mathcal{W}(M, M', h; \mathcal{F})$, $M, M' \in \mathcal{M}$, is a real number, the real matrix
$\mathcal{W}$ of these misfits lies in $\mathcal{N}_{\kappa,h}$ (as $\mathcal{W} \ge 0$ and
$\mathcal{W} \ge \mathcal{E}_B$), and some matrix $B \in \mathcal{N}_{\kappa,h}$ attains the
witness rank: $\operatorname{rank}(B, \beta) = \mathrm{W}(\kappa, \beta, \mathcal{M},
\mathcal{F}, h)$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Assumption 2 and Definition 5; derived here.
