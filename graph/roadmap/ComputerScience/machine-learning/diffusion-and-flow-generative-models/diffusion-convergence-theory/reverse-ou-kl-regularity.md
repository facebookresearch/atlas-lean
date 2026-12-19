# Regularity conditions for the reverse Ornstein–Uhlenbeck KL bound

Fix an integer $d\ge 1$, a horizon $0<T<\infty$, a probability law $q$ on
$\mathbb R^d$ and a measurable score estimate $s:[0,T]\times\mathbb R^d\to\mathbb R^d$.
Write $s_t(x)=s(t,x)$. Let $X$ be the forward Ornstein–Uhlenbeck process

$$
dX_t=-X_t\,dt+\sqrt{2}\,dB_t,\qquad X_0\sim q,
$$

with $B$ a standard $d$-dimensional Brownian motion independent of $X_0$.
Write $q_t$ for the law of $X_t$ and also for its Lebesgue density when it exists.
Use $\|\cdot\|$ for the Euclidean norm. The regularity conditions are:

- The data law $q$ has a $C^2$ density and finite second moment.
- For each $t\in[0,T]$, the density $q_t$ has a spatial log gradient
  $r_t(x)=\nabla_x\log q_t(x)$ on all of $\mathbb R^d$. For every bounded open
  $U\subset\mathbb R^d$,

    $$
    \int_0^T\int_U \bigl(q_t(x)^2+2d\,\|\nabla_x q_t(x)\|^2\bigr)\,dx\,dt<\infty.
    $$

- For each field $a=r,s$ there is a constant $C>0$ such that for every
  $t\in[0,T]$ and $x,y\in\mathbb R^d$,

    $$
    \|a_t(x)\|\le C(1+\|x\|),\qquad
    \|a_t(x)-a_t(y)\|\le C\|x-y\|.
    $$

- Along the forward process the score error satisfies

    $$
    \mathbb E\left[\exp\left(\frac12\int_0^T
    \|r_t(X_t)-s_t(X_t)\|^2\,dt\right)\right]<\infty.
    $$

- For each $t\in[0,T]$ some $k>0$, which may depend on $t$, satisfies
  $q_t(x)=O(\exp(-\|x\|^k))$ as $\|x\|\to\infty$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [$d$-dimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- Y. Song, C. Durkan, I. Murray and S. Ermon, *Maximum Likelihood Training of Score-Based Diffusion Models*, NeurIPS 2021, [§2.1, equation (1), and Table 1](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Paper.pdf) and [Appendix A, p. 15, assumptions (i)–(xii)](https://proceedings.neurips.cc/paper_files/paper/2021/file/0a9fdbb17feb6ccb7ec405cfb85222c4-Supplemental.pdf). Here the variance-preserving schedule is $\beta(t)=2$, with drift $-x$, diffusion coefficient $\sqrt{2}$ and standard Gaussian prior.
