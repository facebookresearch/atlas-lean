# Regret of ELEANOR with low inherent Bellman error

Consider the finite-horizon linear action-value classes with stage dimensions $d_t$, feature maps $\phi_t$, parameter sets $\mathcal B_t$ and inherent Bellman error $\mathcal I$. Let $K\ge 1$ be the number of episodes of length $H$, $T=KH$ the number of steps and $0<\delta<1$.

**Hypotheses.** At every stage $1\le t\le H$ and every admissible pair $(s,a)$ assume:

- Every policy $\pi$ satisfies $|Q_t^\pi(s,a)|\le 1$.
- The features satisfy $\|\phi_t(s,a)\|_2\le L_\phi\le 1$.
- The set $\mathcal B_t$ is compact and $\|\theta\|_2\le \mathcal R_t\le\sqrt{d_t}$ for all $\theta\in\mathcal B_t$.
- For each fixed $V\in\mathcal V_{t+1}$, put $X=R_t(s,a)+V(s')$, where $R_t(s,a)$ and $s'$ are the reward and successor at this pair. Given the full history across episodes and the current pair, each draw has the prescribed joint law, and this centred noise is conditionally $1$-sub-Gaussian: $\mathbb E\exp(u(X-\mathbb EX))\le\exp(u^2/2)$ for every real $u$.

**Planning rule.** ELEANOR receives the features, $\mathcal I$, $\delta$ and the number of episodes $K$, which enters through $\delta'$ below, and uses regularization $\lambda=1$. After observing the initial state $s_{1k}$ of episode $k$, it maximizes $V_1(\bar\theta_1)(s_{1k})$ jointly over $\bar\theta_t\in\mathcal B_t$ for $1\le t\le H$, with $\bar\theta_{H+1}=0$. Write $s_{ti},a_{ti},r_{ti}$ for the state, action and observed reward at stage $t$ of episode $i$, and $x_{ti}=\phi_t(s_{ti},a_{ti})$. The constraints use the ridge estimates

$$
\Sigma_{tk}=I_{d_t}+\sum_{i=1}^{k-1}x_{ti}x_{ti}^\top,\qquad
\widehat\theta_t=\Sigma_{tk}^{-1}\sum_{i=1}^{k-1}x_{ti}
\bigl(r_{ti}+V_{t+1}(\bar\theta_{t+1})(s_{t+1,i})\bigr).
$$

Here $I_{d_t}$ is the identity and the sums are zero for $k=1$. Require, with $\|v\|_M^2=v^\top Mv$,

$$
\|\bar\theta_t-\widehat\theta_t\|_{\Sigma_{tk}}
\le \sqrt{\beta_{tk}}+\mathcal R_t+\sqrt{k}\,\mathcal I.
$$

For the noise allowance use the expression in the proof of Lemma 3, equation (52), before the simplification in (53), rather than the different expression printed in (42). With $\delta'=\delta/(2T)$ it is

$$
\sqrt{\beta_{tk}}=1+\sqrt{\log\det\Sigma_{tk}
+2d_{t+1}\log(1+4\mathcal R_{t+1}L_\phi\sqrt{k})+2\log(1/\delta')}.
$$

The covering term is zero at $t=H$ since the terminal class contains only zero. The policy $\pi_k$ plays a maximizing action for $Q_t(\bar\theta_t)$ at each state visited, using the solution of this single program. If the program has no feasible solution, $\pi_k$ may be any policy.

**Theorem.** With probability at least $1-\delta$ jointly over the episodes, the regret satisfies

$$
\sum_{k=1}^K\bigl(V_1^*(s_{1k})-V_1^{\pi_k}(s_{1k})\bigr)
\le \widetilde O\!\left(
\sqrt K\sum_{t=1}^H d_t+K\mathcal I\sum_{t=1}^H\sqrt{d_t}
\right).
$$

The notation hides logarithmic factors in the dimensions, $H$, $K$ and $1/\delta$. This is a statistical guarantee: the paper leaves efficient solution of the global optimization problem open.

## Depends on

- [Linear action-value classes for finite-horizon exploration](linear-action-value-classes.md)
- [Inherent Bellman error of linear action-value classes](inherent-bellman-error.md)
- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Sub-Gaussian moment-generating function](../../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
- [Gram matrix of the actions](../../multi-armed-bandits/linear-bandits/elliptical-gram.md)
- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Uniform confidence, feasibility and regret decomposition for ELEANOR](eleanor-confidence-and-optimism.md)
- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)

## Sources

- A. Zanette, A. Lazaric, M. Kochenderfer and E. Brunskill, [*Learning Near Optimal Policies with Low Inherent Bellman Error*](https://proceedings.mlr.press/v119/zanette20a/zanette20a.pdf), ICML 2020, PMLR 119, §4, Definition 2, equations (4)–(5), Algorithm 1 and the discussion of computation, pp. 10981–10982; §5, Assumption 1 and Theorem 1, pp. 10982–10983; §8, p. 10984, for regret. See also [arXiv:2003.00153v3](https://arxiv.org/pdf/2003.00153v3), Assumption 1 and Theorem 1, pp. 5–6.
- Same authors and paper, [ICML supplement](https://proceedings.mlr.press/v119/zanette20a/zanette20a-supp.pdf), §C.2, Definition 3 and Lemmas 2–3, PDF pp. 20–22, especially (50)–(52) for the noise term before the determinant estimate; §C.5, proof of Theorem 1, PDF pp. 26–27, (78)–(97).
