# The witnessed model misfit can be smaller than the average of per-context suprema

There
are models $M^\star$ and $M'$ of a contextual decision process with horizon $1$, four contexts and
one action, and a finite symmetric class $\mathcal{F}$ of measurable test functions bounded by $1$,
such that at step $0$, with $M^\star$ the true model, the witnessed model misfit of $M'$ is
$\mathcal{W} = 0$ while the average over $x_0 \sim P_0$ of the per-context suprema
$\sup_{f \in \mathcal{F}} \big( \mathbb{E}_{M'_{x_0, a_0}} f - \mathbb{E}_{M^\star_{x_0, a_0}}
f \big)$ is $2$. The proof takes contexts $0, 1$ on the first level and $2, 3$ on the second, the
uniform initial distribution on $\{0, 1\}$, zero rewards, $M^\star$ moving $0 \mapsto 3$ and
$1 \mapsto 2$, $M'$ moving $0 \mapsto 2$ and $1 \mapsto 3$, and $\mathcal{F} = \{f, -f\}$ with
$f(x, a, r, x') = 1$ if $x' = 2$ and $-1$ otherwise: the difference for $f$ is $2$ at the context
$0$ and $-2$ at the context $1$.

## Sources

- derived here, for the witnessed model misfit of W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, *Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*, COLT 2019, PMLR 99:2898–2933; arXiv:1811.08540v3, Definition 3, which takes one test function for all contexts.
