# Bernstein confidence bound for the ridge estimate

Under the [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md), fix $\mu^\ast\in\mathbb R^d$ and let $y_t=\langle\mu^\ast,x_t\rangle+\eta_t$, $b_t=\sum_{i=1}^t y_i x_i$ and the regularized least-squares estimate $\mu_t=Z_t^{-1}b_t$. With probability at least $1-\delta$, simultaneously for every $t\ge1$,

$$
\lVert\mu_t-\mu^\ast\rVert_{Z_t}
\le\beta_t+\sqrt\lambda\,\lVert\mu^\ast\rVert_2.
$$

## Depends on

- [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md)
- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Bernstein self-normalized bound for the vector-valued noise sum](bernstein-self-normalized-noise-bound.md)

## Proof outline

Use

$$
\mu_t-\mu^\ast=Z_t^{-1}(d_t-\lambda\mu^\ast).
$$

The triangle inequality, $Z_t\succeq\lambda I$ and the Bernstein self-normalized noise bound give the result on the same event.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Theorem 2, second inequality in equation (3), and Appendix B.1, equation (38). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
