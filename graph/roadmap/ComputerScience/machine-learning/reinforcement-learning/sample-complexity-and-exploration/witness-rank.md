# Witness rank of a class of models of a contextual decision process

Let $M^\star$ (the
true model) be a model of a contextual decision process on contexts $\mathcal{X}$, whose
singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{M}$ be a finite set of
models, each model $M$ with a policy $\pi_M$, any deterministic policy given as an argument (the
source takes $\pi_M$ to be an optimal policy of $M$), let $\mathcal{F}$ be a set of functions
$\mathcal{X} \times \mathcal{A} \times \mathbb{R} \times \mathcal{X} \to \mathbb{R}$, and
$\kappa, \beta \in \mathbb{R}$, $h \in \mathbb{N}$. Let $\mathcal{N}_{\kappa,h}$ be the set of
real matrices $B$ with rows and columns indexed by $\mathcal{M}$ such that

$$
\kappa\, \mathcal{E}_B(M, M', h) \le B(M, M') \le \mathcal{W}(M, M', h; \mathcal{F})
\qquad \text{for all } M, M' \in \mathcal{M},
$$

with the average Bellman error and the witnessed model misfit taken at $\pi = \pi_M$ and
$\pi' = \pi_{M'}$. The witness rank is

$$
\mathrm{W}(\kappa, \beta, \mathcal{M}, \mathcal{F}, h) =
\inf_{B \in \mathcal{N}_{\kappa,h}} \operatorname{rank}(B, \beta)
\in \mathbb{N} \cup \{\infty\},
$$

the infimum in $\mathbb{N} \cup \{\infty\}$ of the factorization ranks with row-norm products
at most $\beta$ (`Matrix.boundedFactorizationRank`) of the matrices of
$\mathcal{N}_{\kappa,h}$, which is $\infty$ when $\mathcal{N}_{\kappa,h}$ is empty.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 5, which writes the infimum as a minimum, for $\kappa \in (0, 1]$ and $h \in [H]$ numbered $h + 1$.
