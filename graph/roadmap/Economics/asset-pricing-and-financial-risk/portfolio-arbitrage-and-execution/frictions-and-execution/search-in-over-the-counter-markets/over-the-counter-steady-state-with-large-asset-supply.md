# Over-the-counter steady state and fast-search limits with a large asset supply

In the [investor-type mass dynamics](investor-type-masses.md) with $\lambda, \rho, \lambda_u, \lambda_d > 0$, let $y = \lambda_u/(\lambda_u + \lambda_d) \le s < 1$. Then there is exactly one [steady state](steady-state-investor-type-masses.md) in $[0, 1]^4$, and in it $\mu_{hn} \le \mu_{lo}$. With interdealer price $M = V_l$ if $s > y$ and $M = \tilde q V_h + (1 - \tilde q) V_l$ for a fixed $\tilde q \in [0, 1]$ if $s = y$, the steady-state reservation values are given by the formulas of the [price page](steady-state-reservation-values-and-prices.md) with

$$\psi_d = \lambda_d + 2\lambda\mu_{lo}(1 - q) + (1 - \tilde q)\rho(1 - z)$$

and $\psi_u = \lambda_u + 2\lambda\mu_{hn} q + \tilde q \rho(1 - z)$, where $\tilde q = 0$ if $s > y$. The Walrasian price is $(1 - \delta)/r$ if $s > y$, and any price in $[(1 - \delta)/r, 1/r]$ if $s = y$. For sequences of intensities with $\lambda_k \to \infty$ and $0 < q < 1$, or with $\rho_k \to \infty$ and $z < 1$, the steady-state masses converge to the Walrasian masses $\mu^*_{ho} = y$, $\mu^*_{hn} = 0$, $\mu^*_{lo} = s - y$, $\mu^*_{ln} = 1 - s$ and the steady-state prices to a Walrasian price.

## Depends on

- [Steady-state investor-type masses](steady-state-investor-type-masses.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof depends on

- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof route

A proof must treat the case $s \ge y$ directly: the steady-state quadratic for $s \ge y$ (in $\mu_{hn}$), the reduced linear system with general $\tilde q$ via the matrix identity (A.7), and the three limit cases, using the limits of $\lambda\mu_{lo}$ and $\lambda\mu_{hn}$ from the proof of Theorem 3.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 2 (the interdealer price and Condition 1), Section 4 (the Walrasian prices for $s \ge \lambda_u/(\lambda_u + \lambda_d)$ and Theorem 3); Appendix, the proofs of Proposition 1 (the case $y \le s$), Theorem 2 ((A.6)–(A.7)) and Theorem 3.
