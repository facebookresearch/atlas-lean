# Bernstein self-normalized concentration

Let $d\ge1$, let $(\mathcal G_t)_{t\ge1}$ be a filtration, let $x_t\in\mathbb R^d$ be $\mathcal G_t$-measurable and let $\eta_t\in\mathbb R$ be $\mathcal G_{t+1}$-measurable. Suppose $R,L,\sigma,\lambda>0$, $\delta\in(0,1)$ and, almost surely for every $t$, $|\eta_t|\le R$, $\mathbb E[\eta_t\mid\mathcal G_t]=0$, $\mathbb E[\eta_t^2\mid\mathcal G_t]\le\sigma^2$ and $\lVert x_t\rVert_2\le L$. With $Z_t=\lambda I+\sum_{i=1}^t x_ix_i^{\mathsf T}$, with probability at least $1-\delta$, simultaneously for every $t\ge1$,

$$
\left\lVert\sum_{i=1}^t x_i\eta_i\right\rVert_{Z_t^{-1}}
\le 8\sigma\sqrt{d\log\!\left(1+\frac{tL^2}{d\lambda}\right)\log\!\left(\frac{4t^2}{\delta}\right)}
+4R\log\!\left(\frac{4t^2}{\delta}\right).
$$

## Idea

A rank-one inverse update decomposes the squared self-normalized norm into a linear martingale cross term and a quadratic noise term. Stopping at the proposed radius makes the cross term bounded; Freedman's inequality and the elliptical potential lemma control both terms uniformly in time. Induction then removes the stopping indicators. Applying the resulting bound to the normal equations gives the confidence ellipsoid for the regularized least-squares estimate.

## Statements

- [Bernstein self-normalized bound for the vector-valued noise sum](bernstein-self-normalized-noise-bound.md)
- [Bernstein self-normalized martingale data](bernstein-self-normalized-martingale-data.md): the filtration, conditional-moment assumptions, regularized Gram matrix, self-normalized norm and confidence radius.
- [Rank-one recursion for the self-normalized noise sum](rank-one-self-normalized-recursion.md): the deterministic decomposition used by the proof.
- [Freedman's inequality for real-valued martingale differences on a general filtered probability space](freedman-inequality-general-filtration.md): the predictable-variance concentration step used for both stochastic terms.
- [Uniform bound for the stopped self-normalized cross term](stopped-self-normalized-cross-term-bound.md): the first Freedman step.
- [Uniform bound for the self-normalized quadratic noise term](self-normalized-quadratic-noise-bound.md): the second Freedman step.
- [Bernstein confidence bound for the ridge estimate](bernstein-ridge-estimate-bound.md): the regularized least-squares corollary.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Theorem 2 and Appendix B.1. [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
