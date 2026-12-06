# Multidimensional Yamada–Watanabe–Engelbert duality for SDEs

For a multidimensional Itô SDE $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dB_t$ with Borel coefficients, strong existence together with pathwise uniqueness is equivalent to weak existence together with pathwise uniqueness, and implies uniqueness in law.

Fix $d, m \ge 1$, let $b : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be Borel measurable, and let $\mu$ be a probability measure on $\mathbb{R}^d$. Consider the stochastic differential equation

$$
dX_t = b(t, X_t)\, dt + \sigma(t, X_t)\, dB_t, \qquad X_0 \sim \mu,
$$

driven by an $m$-dimensional Brownian motion $B$ on canonical Polish path space $W_m = C([0, \infty), \mathbb{R}^m)$. Then:

1. **Yamada–Watanabe implication:** weak existence for initial law $\mu$ combined with pathwise uniqueness implies both uniqueness in law (jointly for $(X_0, B, X)$) and the existence of a universally measurable, adapted strong-solution functional $F_\mu : \mathbb{R}^d \times W_m \to W_d$ such that $X = F_\mu(X_0, B)$ is the unique strong solution on every filtered space carrying $(X_0, B)$ with $X_0 \sim \mu$.

2. **Engelbert–Cherny converse:** conversely, if a strong solution exists for every admissible setup with initial law $\mu$ and uniqueness in law holds (jointly for $(X_0, B, X)$, or equivalently for $X$ alone when $B$ is recoverable), then pathwise uniqueness holds and all solutions agree with $F_\mu(X_0, B)$.

## Depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Gluing two weak solutions over a common initial value and Brownian motion](../gluing-two-weak-solutions-over-a-common-initial.md)

## Proof depends on

- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Gluing two weak solutions over a common initial value and Brownian motion](../gluing-two-weak-solutions-over-a-common-initial.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.3, Proposition 5.3.20 and Corollary 5.3.23.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic Modelling 99, Springer (2021), [Springer](https://link.springer.com/book/10.1007/978-3-030-61871-1), Chapter 32 (Yamada–Watanabe–Engelbert duality for SDEs; 2nd ed., Theorem 21.14).
- A. S. Cherny, *On the uniqueness in law and the pathwise uniqueness for stochastic differential equations*, Theory Probab. Appl. 46 (2002), 406–419, [DOI](https://doi.org/10.1137/S0040585X97979093).
