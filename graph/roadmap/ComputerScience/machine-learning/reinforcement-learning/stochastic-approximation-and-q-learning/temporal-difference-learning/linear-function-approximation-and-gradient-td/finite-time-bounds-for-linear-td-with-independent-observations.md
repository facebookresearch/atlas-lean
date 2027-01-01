# Finite-time bounds for linear TD(0) with independent observations

In the setting of [the mean direction of linear TD(0)](td-mean-direction-is-a-pseudo-gradient.md), with its $h_\theta$, $\theta^*$, $\sigma^2$, $\lVert\cdot\rVert_\Sigma$ and smallest eigenvalue $\omega>0$ of $\Sigma$, let $O_0,O_1,\dots$ be independent stationary observations, let $\theta_0\in\mathbb R^d$ be fixed, and

$$
\theta_{t+1}=\theta_t+\alpha_t\,h_{\theta_t}(O_t),\qquad\bar\theta_T=\frac1T\sum_{t<T}\theta_t\qquad(T\ge1).
$$

1. If $T\ge(8/(1-\gamma))^2$ and $\alpha_t=1/\sqrt T$ for $t<T$, then

    $$
    \mathbb E\lVert\bar\theta_T-\theta^*\rVert_\Sigma^2\le\frac{\lVert\theta_0-\theta^*\rVert_2^2+2\sigma^2}{\sqrt T\,(1-\gamma)} .
    $$

2. If $\alpha_t=\alpha$ for all $t$ with $0<\alpha\le(1-\gamma)/8$, then

    $$
    \mathbb E\lVert\theta_T-\theta^*\rVert_2^2\le e^{-\alpha(1-\gamma)\omega T}\lVert\theta_0-\theta^*\rVert_2^2+\frac{2\alpha\sigma^2}{(1-\gamma)\omega} .
    $$

3. If $\alpha_t=\beta/(\lambda+t)$ with $\beta=\frac2{(1-\gamma)\omega}$ and $\lambda=\frac{16}{(1-\gamma)^2\omega}$, then

    $$
    \mathbb E\lVert\theta_T-\theta^*\rVert_2^2\le\frac\nu{\lambda+T},\qquad\nu=\max\Bigl\{\frac{8\sigma^2}{(1-\gamma)^2\omega^2},\ \frac{16\lVert\theta_0-\theta^*\rVert_2^2}{(1-\gamma)^2\omega}\Bigr\} .
    $$

Here $\lVert\theta-\theta^*\rVert_\Sigma$ is the distance of the predicted values $\phi(i)^\top\theta$ and $\phi(i)^\top\theta^*$ in the stationary norm. Every bound contains the initial error, so none vanishes for $\sigma=0$ unless $\theta_0=\theta^*$.

## Depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md)

## Proof depends on

- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md), for the one-step recursion
- [Feature norm equivalence for linear TD](linear-td-feature-norm-equivalence.md): the least-eigenvalue comparison $\omega\lVert x\rVert_2^2\le\lVert x\rVert_\Sigma^2$, which passes from the error of the predicted values to the error of the parameters in items 2 and 3

## Expansion

A good expansion first compares the statement with the cited theorem, and then gives a page for the recursion of the mean squared distance to $\theta^*$, from which the three items follow by summation and induction.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, Theorems 2 and 3, with numbering as in arXiv:1806.02450v2, <https://doi.org/10.1287/opre.2020.2024>, for the bounds with independent observations; item 2 is stated there for $\alpha\le\omega(1-\gamma)/8$ (not read; unverified). The proof is derived here.
