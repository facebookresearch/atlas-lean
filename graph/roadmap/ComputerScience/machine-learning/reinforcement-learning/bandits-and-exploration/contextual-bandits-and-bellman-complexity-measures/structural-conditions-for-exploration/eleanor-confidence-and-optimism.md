# Uniform confidence, feasibility and regret decomposition for ELEANOR

This node covers the steps connecting a uniform bound on the noise in the Bellman backups to the regret decomposition for ELEANOR. The setting is that of Zanette et al., Assumption 1 and Algorithm 1, with horizon $H$, inherent Bellman error $\mathcal I$ and regularization $\lambda=1$.

Take the noise allowance $\sqrt{\beta_{tk}}$ in the form of supplement (52) at $\lambda=1$ and $\delta'=\delta/(2T)$, as on the regret page, both in the failure event and in the radius of the program. In episode $k$, outside the failure event of Definition 3, the sequence obtained by minimizing the uniform Bellman residual backwards from the terminal zero function is feasible for the global program. If $s_{1k}$ is the starting state, the maximum $\bar V_{1k}(s_{1k})$ of that program satisfies

$$
\bar V_{1k}(s_{1k})\ge V_1^*(s_{1k})-H\mathcal I.
$$

Here $V_1^*$ is the optimal value. The failure event tests every stage and every next-stage value function in the class, not just the one selected by the program.

## Expansion

- State the joint planning constraints and the one-step bound on the Bellman residual for a feasible solution (Definition 2 and Lemma 1).
- Bound the projection of the approximation errors and the regularization term in the inverse Gram norm (Lemmas 8–9).
- Give the uniform self-normalized bound for reward and transition noise by covering the next parameter set, with the allowance of (50)–(52) rather than the printed (42), which has $\mathcal R_t$ and $\log(1/\delta')$ in place of $\mathcal R_{t+1}$ and $2\log(1/\delta')$, and account for all stages and episodes (Definition 3 and Lemmas 2–4).
- Define the backward sequence of best uniform approximants and state its stagewise accuracy, feasibility and initial-state optimism (Definition 4 and Lemmas 6–7).
- Separate the regret into the initial optimism gap, residuals and martingale fluctuations, then sum the confidence widths using the elliptical potential lemma (§C.5).

## Depends on

- [Linear action-value classes for finite-horizon exploration](linear-action-value-classes.md)
- [Inherent Bellman error of linear action-value classes](inherent-bellman-error.md)
- [Sub-Gaussian moment-generating function](../../../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
- [Gram matrix of the actions](../../multi-armed-bandits/linear-bandits/elliptical-gram.md)
- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)
- [Self-normalized bound for vector-valued martingales](../../sample-complexity-and-exploration/structured-function-approximation/self-normalized-bound-for-vector-martingales.md)
- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)

## Sources

- A. Zanette, A. Lazaric, M. Kochenderfer and E. Brunskill, [*Learning Near Optimal Policies with Low Inherent Bellman Error*](https://proceedings.mlr.press/v119/zanette20a/zanette20a.pdf), ICML 2020, PMLR 119, §§4–5, Definition 2, Algorithm 1 and Assumption 1, pp. 10981–10982; §§8.1–8.3, pp. 10984–10986, especially (9) and (11).
- Same authors and paper, [ICML supplement](https://proceedings.mlr.press/v119/zanette20a/zanette20a-supp.pdf), §§C.1–C.2, PDF pp. 18–22, Lemmas 1–5 and Definition 3; §§C.3–C.4, PDF pp. 23–25, Definition 4 and Lemmas 6–7, especially (64); §§C.5–C.7, PDF pp. 26–30, (78)–(97) and Lemmas 8–9.
