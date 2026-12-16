# Witness rank of a class of models of a contextual decision process over all steps

Let
$M^\star$ (the true model) be a model of a contextual decision process with horizon $H$ on
contexts whose singletons are measurable, let $\mathcal{M}$ be a finite set of models, each model
$M$ with a policy $\pi_M$, any deterministic policy given as an argument (the source takes
$\pi_M$ to be an optimal policy of $M$), let $\mathcal{F}$ be a set of test functions and
$\kappa, \beta \in \mathbb{R}$. The witness rank over all steps is

$$
\mathrm{W}_\kappa = \max_{h \in [H]} \mathrm{W}(\kappa, \beta, \mathcal{M}, \mathcal{F}, h),
$$

the supremum in $\mathbb{N} \cup \{\infty\}$ over the steps $h = 0, \dots, H - 1$ of the witness
rank, which is $0$ for $H = 0$.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Section 5.3.
