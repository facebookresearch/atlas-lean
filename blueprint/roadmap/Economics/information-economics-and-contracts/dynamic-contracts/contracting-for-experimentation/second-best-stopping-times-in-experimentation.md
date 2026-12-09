# Second-best stopping times in experimentation

This page treats a principal who hires an agent to experiment on a project of uncertain quality, when the agent's ability and his effort are both hidden from the principal. It asks how long an optimal menu of contracts has each ability type experiment, compared with the first-best length.

A principal hires an agent to work on a project that is good with common prior probability $\beta_0 \in (0, 1)$. The agent privately knows his ability $\theta \in \{L, H\}$, and the principal's prior that $\theta = H$ is $\mu_0 \in (0, 1)$. In each period $t = 1, 2, \dots$ the agent may work, at cost $c > 0$, or shirk, unobserved by the principal. If he works and the project is good, it succeeds in that period with probability $\lambda_\theta$, where $1 > \lambda_H > \lambda_L > 0$. Otherwise it does not succeed. Success is publicly observed, worth $1$ to the principal, and ends the need for effort. Both parties are risk neutral with quasilinear utility and a common discount factor $\delta \in (0, 1]$.

At date zero the principal commits to a menu of contracts. A *contract* $C = (T, W_0, b, l)$ specifies a termination date $T$, an up-front transfer $W_0$, a transfer $b_t$ paid in period $t \le T$ if the project succeeds in period $t$, and a transfer $l_t$ paid in period $t \le T$ if it has not succeeded by period $t$. Transfers may have either sign (no limited liability). An *optimal menu* $(C^H, C^L)$ with recommended effort plans maximizes the principal's expected payoff subject to the agent's effort incentive constraints, participation constraints (time-zero utility at least $0$) and self-selection constraints between the two contracts.

With effort in every period up to $t - 1$ and no success, the belief that the project is good at the start of period $t$ is

$$
\bar\beta^\theta_t = \beta_0 (1 - \lambda_\theta)^{t-1} / \bigl(\beta_0 (1 - \lambda_\theta)^{t-1} + 1 - \beta_0\bigr)
$$

for $t \ge 1$, and $\bar\beta^\theta_0 = \beta_0$. The *first-best stopping time* is

$$
\bar t_\theta = \max\{t \ge 0 : \bar\beta^\theta_t \lambda_\theta \ge c\}.
$$

Throughout, experimentation is efficient for both types: $\beta_0 \lambda_\theta > c$ for $\theta \in \{L, H\}$, so that $\bar t_\theta \ge 1$.

**Theorem.** In every optimal menu each type $\theta$ is induced to work, as long as success has not occurred, for some number of periods $t_\theta$, and $t_L \le \bar t_L$. Moreover, some optimal menu has $t_H = \bar t_H$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Theorem 2. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript, identified by the repository's publisher statement as the pre-copyedited version accepted for publication.
