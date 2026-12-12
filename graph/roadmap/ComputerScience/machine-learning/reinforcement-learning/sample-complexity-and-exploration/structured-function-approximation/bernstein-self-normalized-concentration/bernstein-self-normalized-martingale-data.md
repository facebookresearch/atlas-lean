# Bernstein self-normalized martingale data

Let $d \ge 1$, let $(\mathcal G_t)_{t \ge 1}$ be a filtration on a probability space, and let $(x_t,\eta_t)_{t\ge1}$ be a stochastic process with $x_t\in\mathbb R^d$ measurable with respect to $\mathcal G_t$ and $\eta_t\in\mathbb R$ measurable with respect to $\mathcal G_{t+1}$. Fix $R,L,\sigma,\lambda>0$ and $\delta\in(0,1)$, and assume almost surely, for every $t\ge1$,

$$
|\eta_t|\le R,\qquad \mathbb E[\eta_t\mid\mathcal G_t]=0,\qquad \mathbb E[\eta_t^2\mid\mathcal G_t]\le\sigma^2,\qquad \lVert x_t\rVert_2\le L.
$$

For $t\ge0$ define the regularized Gram matrix, noise sum and self-normalized radius by

$$
Z_t=\lambda I+\sum_{i=1}^t x_i x_i^{\mathsf T},\qquad d_t=\sum_{i=1}^t x_i\eta_i,\qquad r_t=\lVert d_t\rVert_{Z_t^{-1}},
$$

with empty sums zero, and for $t\ge1$ put

$$
w_t=\lVert x_t\rVert_{Z_{t-1}^{-1}},\qquad
\beta_t=8\sigma\sqrt{d\log\!\left(1+\frac{tL^2}{d\lambda}\right)\log\!\left(\frac{4t^2}{\delta}\right)}+4R\log\!\left(\frac{4t^2}{\delta}\right).
$$

Set $r_0=\beta_0=0$ and let $E_t$ be the indicator of the event $r_s\le\beta_s$ for every $0\le s\le t$.

For a fixed $\mu^\ast\in\mathbb R^d$, also define $y_t=\langle\mu^\ast,x_t\rangle+\eta_t$, $b_t=\sum_{i=1}^t y_i x_i$, and the regularized least-squares estimate $\mu_t=Z_t^{-1}b_t$.

## Depends on

- [Filtrations and stopping times](../../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Gram matrix of the actions](../../../multi-armed-bandits/linear-bandits/elliptical-gram.md)
- [Quadratic form of an action in the inverse Gram matrix](../../../multi-armed-bandits/linear-bandits/elliptical-quadratic.md)
- [Ridge estimate](../../../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

None.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Theorem 2 and Appendix B.1, equation (25). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
