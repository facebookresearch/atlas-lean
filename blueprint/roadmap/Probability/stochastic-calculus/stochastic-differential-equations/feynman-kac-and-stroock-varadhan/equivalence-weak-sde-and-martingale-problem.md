# Equivalence of weak SDE solutions and the Stroock–Varadhan martingale problem

For Borel coefficients $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^{d \times m}$ with $a = \sigma \sigma^\top$, weak solutions to $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dB_t$ correspond bijectively in law to solutions of the Stroock–Varadhan martingale problem for $(b, a)$.

Fix $d, m \ge 1$, let $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be Borel measurable and locally bounded, set $a = \sigma \sigma^\top$, and let $\mu$ be a probability measure on $\mathbb{R}^d$.

1. If $(X, B)$ is a weak solution to $dX_t = b(t, X_t)\, dt + \sigma(t, X_t)\, dB_t$ with initial law $X_0 \sim \mu$ on some filtered probability space, then the path law $\mathbb{P}_X$ on $C([0, \infty), \mathbb{R}^d)$ solves the Stroock–Varadhan martingale problem for $(b, a)$ with initial law $\mu$.

2. Conversely, if $\mathbb{P}$ solves the Stroock–Varadhan martingale problem for $(b, a)$ with initial law $\mu$, then on a suitable enlargement of the canonical filtered space there exists an $m$-dimensional Brownian motion $B$ such that the canonical process $X$ satisfies $X_t = X_0 + \int_0^t b(s, X_s)\, ds + \int_0^t \sigma(s, X_s)\, dB_s$ almost surely for all $t \ge 0$.

In particular, weak existence (respectively, uniqueness in law) for the SDE holds if and only if existence (respectively, uniqueness) holds for the martingale problem for $(b, a)$.

## Depends on

- [Weak SDE representation of one-dimensional martingale-problem solutions](../weak-sde-representation-of-one-dimensional-marti.md)
- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Weak SDE representation of one-dimensional martingale-problem solutions](../weak-sde-representation-of-one-dimensional-marti.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Lévy's characterization of multidimensional Brownian motion](../../construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.4, Proposition 5.4.6 and Corollary 5.4.8.
- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Classics in Mathematics, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28999-2), Chapter 4, Theorem 4.5.1 and Chapter 5, Section 5.3.
