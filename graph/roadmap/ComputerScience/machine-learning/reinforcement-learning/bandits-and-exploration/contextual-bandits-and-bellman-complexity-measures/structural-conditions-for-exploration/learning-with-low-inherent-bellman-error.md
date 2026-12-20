# Near-optimal exploration with low inherent Bellman error

With bounded linear action-value features of dimension d_t and inherent Bellman error I, the ELEANOR algorithm achieves regret of order sum_t d_t sqrt K + sum_t sqrt(d_t) I K over K episodes, up to logarithmic factors.

**Theorem (learning with low inherent Bellman error).** Consider an episodic MDP with horizon $H$, timesteps $t \in [H]$, feature maps $\phi_t : \mathcal{S} \times \mathcal{A} \to \mathbb{R}^{d_t}$ and parameter sets $\mathcal{B}_t \subset \mathbb{R}^{d_t}$, with linear classes $\mathcal{Q}_t = \{ Q_t(\theta_t) = \phi_t(\cdot)^\top \theta_t : \theta_t \in \mathcal{B}_t \}$ and the terminal convention $Q_{H+1} \equiv 0$. Write $\mathcal{T}_t$ for the Bellman operator, $(\mathcal{T}_t Q_{t+1})(s, a) = \mathbb{E}\bigl[ R_t(s, a) + \max_{a'} Q_{t+1}(s', a') \bigr]$ with $s' \sim p_t(s, a)$. The inherent Bellman error is

$$
\mathcal{I} = \max_{t \in [H]} \ \sup_{\theta_{t+1} \in \mathcal{B}_{t+1}} \ \inf_{\theta_t \in \mathcal{B}_t} \ \sup_{(s,a)} \Bigl| \phi_t(s, a)^\top \theta_t - \bigl( \mathcal{T}_t Q_{t+1}(\theta_{t+1}) \bigr)(s, a) \Bigr| .
$$

Assume: $|Q^\pi_t(s, a)| \le 1$ for all policies $\pi$ and all $(s, a, t)$; $\|\phi_t(s, a)\|_2 \le L_\phi \le 1$; every $\theta_t \in \mathcal{B}_t$ has $\|\theta_t\|_2 \le R_t \le \sqrt{d_t}$; and for every $Q_{t+1} \in \mathcal{Q}_{t+1}$ and $(s, a, t)$ the noise $X - \mathbb{E} X$ of $X = R_t(s, a) + \max_{a'} Q_{t+1}(s', a')$ is $1$-sub-Gaussian. Then ELEANOR with regularization parameter $\lambda = 1$, which solves a global optimization problem selecting the most optimistic sequence of parameters consistent with regularized least-squares Bellman backups up to confidence radii, satisfies with probability at least $1 - \delta$, jointly over all episodes,

$$
\operatorname{Regret}(K) = \widetilde O\Bigl( \sum_{t=1}^{H} d_t \sqrt{K} + \sum_{t=1}^{H} \sqrt{d_t} \, \mathcal{I} \, K \Bigr),
$$

where $\widetilde O$ hides logarithmic factors in $K$, $d_t$ and $1/\delta$.

## Expansion

The analysis builds confidence sets for the Bellman backups of every parameter in the next-step set simultaneously, via a uniform self-normalized concentration bound over a covering of $\mathcal{B}_{t+1}$, which uses the norm bounds and the sub-Gaussian noise; it shows that the global optimistic program yields value estimates that upper bound the optimal value up to $H\mathcal{I}$, and the regret then telescopes into confidence widths summed by the elliptical potential lemma. Pages needed: the inherent Bellman error, the uniform self-normalized bound over a value-function class, the optimistic global program and its feasibility, the regret decomposition, and the elliptical potential lemma.

## Depends on

- [Linear MDP](../../sample-complexity-and-exploration/structured-function-approximation/linear-mdp.md)

## Proof depends on

- [Linear MDP](../../sample-complexity-and-exploration/structured-function-approximation/linear-mdp.md)

## Sources

- A. Zanette, A. Lazaric, M. Kochenderfer and E. Brunskill, *Learning near optimal policies with low inherent Bellman error*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 10978-10989, 2020; numbering of arXiv:2003.00153v3, Definition 1, Assumption 1 and Theorem 1. <https://arxiv.org/abs/2003.00153v3>
