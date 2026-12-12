# Uniform bound for the self-normalized quadratic noise term

Under the [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md), define

$$
Q_t=\sum_{i=1}^t\frac{\eta_i^2w_i^2}{1+w_i^2}.
$$

With probability at least $1-\delta/2$, simultaneously for every $t\ge1$,

$$
Q_t\le\frac{1}{4}\beta_t^2.
$$

## Depends on

- [Bernstein self-normalized martingale data](bernstein-self-normalized-martingale-data.md)

## Proof depends on

- [Freedman's maximal inequality for adaptive supermartingales](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)
- [Elliptical potential lemma](../../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)

## Expansion

Center each summand by its conditional expectation. The resulting martingale differences are bounded in magnitude by $2R^2$, and their predictable quadratic variation is at most $2R^2\sigma^2d\log(1+tL^2/(d\lambda))$. Apply Freedman's inequality with failure probability $\delta/(4t^2)$, use the conditional second-moment bound and the elliptical potential lemma, and take the union bound over $t$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, Lemma 14 and equations (31)–(34). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
