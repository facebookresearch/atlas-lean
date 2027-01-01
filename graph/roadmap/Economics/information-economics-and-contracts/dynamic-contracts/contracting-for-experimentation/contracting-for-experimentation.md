# Contracting for experimentation with hidden ability and hidden effort

A principal hires an agent to work on a project that is good with common prior probability $\beta_0 \in (0, 1)$. The agent privately knows his ability $\theta \in \{L, H\}$; the principal's prior that $\theta = H$ is $\mu_0 \in (0, 1)$. In each period $t = 1, 2, \dots$ the agent may work, at cost $c > 0$, or shirk, unobserved by the principal. If he works and the project is good, it succeeds in that period with probability $\lambda_\theta$, where $1 > \lambda_H > \lambda_L > 0$; otherwise it does not succeed. Success is publicly observed, worth $1$ to the principal, and ends the need for effort. Both parties are risk neutral with quasilinear utility and a common discount factor $\delta \in (0, 1]$.

At date zero the principal commits to a menu of contracts. A *contract* $C = (T, W_0, b, l)$ specifies a termination date $T$, an up-front transfer $W_0$, a transfer $b_t$ paid in period $t \le T$ if the project succeeds in period $t$, and a transfer $l_t$ paid in period $t \le T$ if it has not succeeded by period $t$; transfers may have either sign (no limited liability). An *optimal menu* $(C^H, C^L)$ with recommended effort plans maximizes the principal's expected payoff subject to the agent's effort incentive constraints, participation constraints (time-zero utility at least $0$) and self-selection constraints between the two contracts.

With effort in every period up to $t - 1$ and no success, the belief that the project is good at the start of period $t$ is

$$
\bar\beta^\theta_t = \beta_0 (1 - \lambda_\theta)^{t-1} / \bigl(\beta_0 (1 - \lambda_\theta)^{t-1} + 1 - \beta_0\bigr)
$$

for $t \ge 1$, and $\bar\beta^\theta_0 = \beta_0$; the *first-best stopping time* is

$$
\bar t_\theta = \max\{t \ge 0 : \bar\beta^\theta_t \lambda_\theta \ge c\}.
$$

Throughout, experimentation is efficient for both types: $\beta_0 \lambda_\theta > c$ for $\theta \in \{L, H\}$, so that $\bar t_\theta \ge 1$.

**Theorem.**

1. If there is no moral hazard (effort observable and contractible) or no adverse selection (ability known), the principal implements the first best and extracts all the surplus.
2. In every optimal menu each type $\theta$ is induced to work, as long as success has not occurred, for some number of periods $t_\theta$, and $t_L \le \bar t_L$. Moreover, if an optimal menu exists, some optimal menu has $t_H = \bar t_H$.

Only the combination of hidden ability and hidden effort distorts experimentation, and then, if an optimal menu exists, only for the low type, while the high type's experimentation can be kept at its first-best length ("no distortion at the top"), although the rent arises from the high type's ability to mimic the low type's contract while privately learning at a different rate.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the source proof uses only the model and its own computations.

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 2 (environment and contracts), Section 3.1 (first best, (3)–(4), and Assumption 1), Theorem 1, Section 4 (the principal's program) and Theorem 2 with its proof in Appendix A. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript, identified by the repository's publisher statement as the pre-copyedited version accepted for publication. The existence condition in item 2 and in the paragraph after the theorem follows the source: Theorem 2 (p. 1050) is stated for optimal menus, and its proof starts from a solution of the principal's program (Appendix A.1, p. 1066) and shows that the high type's contract in a solution can be taken to have him work in each of $\bar t_H$ periods (Appendix A.4, p. 1072); the source constructs optimal menus when $\bar t_H > \bar t_L$ (Theorem 3, p. 1051) and when $\delta = 1$ and $\bar t_H \le \bar t_L$ (Theorem 5, p. 1061), and says that it does not characterize the optimal contracts when $\delta < 1$ and $\bar t_H \le \bar t_L$ (end of Section 6, p. 1064). These page numbers are those of the published version, read as posted on the second author's website.
