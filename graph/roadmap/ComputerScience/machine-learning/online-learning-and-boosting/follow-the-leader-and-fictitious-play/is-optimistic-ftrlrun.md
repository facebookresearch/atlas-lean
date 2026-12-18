# Optimistic follow-the-regularized-leader run

For a set $K$ in a real normed space $E$, a
regularizer $R : E \to \mathbb{R}$, a step size $\eta$ and continuous linear losses
$\ell_t : E \to \mathbb{R}$, the sequence $x$ is a run of optimistic follow the regularized leader
with the previous loss as its prediction when $x_0 \in K$ minimizes $R$ over $K$ and, for every
$t$, the play $x_{t+1}$ of round $t + 1$ lies in $K$ and minimizes
$y \mapsto \eta \bigl(\sum_{s=1}^{t} \ell_s(y) + \ell_t(y)\bigr) + R(y)$ over $K$: the losses
$\ell_1, \dots, \ell_t$ of the rounds played so far, plus the loss $\ell_t$ of the last round as
the prediction of the next ($\ell_0$ is the prediction for round $1$).

## Sources

- introduced here, for the optimistic follow the regularized leader with recency bias of V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning in Games*, NeurIPS 2015, arXiv:1507.00407v5, §3.1.2, which is stated there on the simplex for utilities, from $w^0 = \operatorname{argmin} R$.
