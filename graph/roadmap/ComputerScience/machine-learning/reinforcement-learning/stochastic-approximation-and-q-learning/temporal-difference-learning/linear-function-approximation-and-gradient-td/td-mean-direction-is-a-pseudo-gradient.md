# The mean direction of linear TD(0) is a pseudo-gradient

Let $P$ be a stochastic matrix on a finite nonempty set $S$ with a stationary probability vector $\pi$, let $0\le\gamma<1$, and let $\phi(i)\in\mathbb R^d$, $i\in S$, be feature vectors with $\lVert\phi(i)\rVert_2\le1$. An *observation* is a triple $O=(i,r,j)$ of a state, a reward and a next state. It is *stationary* if $i$ has the law $\pi$, $j$ has the law $P(i,\cdot)$ given $i$, and the reward, with a law that depends on $(i,j)$ only, satisfies $|r|\le r_{\max}$. The *TD(0) direction* at $\theta\in\mathbb R^d$ is

$$
h_\theta(O)=\bigl(r+\gamma\,\phi(j)^\top\theta-\phi(i)^\top\theta\bigr)\phi(i),
$$

and $\bar h(\theta)=\mathbb E[h_\theta(O)]$ is its mean for a stationary observation. Put $\Sigma=\sum_i\pi_i\phi(i)\phi(i)^\top$ and $\lVert x\rVert_\Sigma^2=x^\top\Sigma x=\sum_i\pi_i(\phi(i)^\top x)^2$, and suppose that the smallest eigenvalue $\omega$ of $\Sigma$ is positive. Then there is exactly one $\theta^*$ with $\bar h(\theta^*)=0$. With $\sigma^2=\mathbb E\lVert h_{\theta^*}(O)\rVert_2^2$, for every $\theta\in\mathbb R^d$:

1. $\langle\theta^*-\theta,\bar h(\theta)\rangle\ge(1-\gamma)\lVert\theta-\theta^*\rVert_\Sigma^2$;
2. $\mathbb E\lVert h_\theta(O)\rVert_2^2\le2\sigma^2+8\lVert\theta-\theta^*\rVert_\Sigma^2$.

So $-\bar h$ behaves like the gradient of a strongly convex function with minimum at $\theta^*$, although in general it is not a gradient. For irreducible aperiodic chains item 1 is the case $\lambda=0$ of the [negative definiteness of the mean TD(λ) update](linear-td-mean-update.md).

## Depends on

- [Stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [A transition matrix is nonexpansive in the stationary norm](stationary-norm-nonexpansiveness.md)

## Expansion

A good expansion first finds the places of these bounds in the paper of Bhandari, Russo and Singal, and then writes both sides with the random variables $\phi(i)^\top(\theta^*-\theta)$ and $\phi(j)^\top(\theta^*-\theta)$, which have the same law.

## Background

- [Bellman residual identity for the mean linear TD update](linear-td-mean-update-bellman-residual.md): the mean direction $\bar h(\theta)$ as the stationary average of the Bellman residual against the features, with the mean reward of a transition in the place of $R(s,s')$.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, Theorems 2 and 3, with numbering as in arXiv:1806.02450v2, <https://doi.org/10.1287/opre.2020.2024>, for the use of these bounds (not read; unverified). The form given here and its proof are derived here.
