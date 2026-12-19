# Uniform bound for the stopped self-normalized cross term

Under the [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md), define

$$
C_t=\sum_{i=1}^t
\frac{2\eta_i x_i^{\mathsf T}Z_{i-1}^{-1}d_{i-1}}{1+w_i^2}\,E_{i-1}.
$$

With probability at least $1-\delta/2$, simultaneously for every $t\ge1$,

$$
C_t\le\frac{3}{4}\beta_t^2.
$$

## Depends on

- [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md)

## Proof depends on

- [Freedman's inequality for bounded martingale differences](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/freedman-inequality.md)
- [Bennett's inequality and its Bernstein relaxation](../../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/bennett-inequality.md)
- [Elliptical potential lemma](../../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md)

## Proof outline

The stopping indicator gives the $i$th summand magnitude at most $R\beta_t\min\{1,2w_i\}$ up to time $t$. Bound its predictable quadratic variation by $8\sigma^2\beta_t^2d\log(1+tL^2/(d\lambda))$, apply Freedman's inequality at fixed $t$ with failure probability $\delta/(4t^2)$, and take the union bound over $t$.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, Lemma 13 and equations (26)–(30). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
