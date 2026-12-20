# Equilibrium search intensities of marketmakers

In the over-the-counter market with a given initial mass distribution, let marketmakers choose a search intensity $\rho$ at technology cost rate $\Gamma(\rho)$, with $\Gamma$ continuously differentiable and strictly convex, $\Gamma(0) = \Gamma'(0) = 0$ and $\Gamma'(\rho) \to \infty$. A monopolistic marketmaker values

$$\pi_M(\rho) = E\int_0^\infty \rho\,\mu_m(t, \rho)(A - B)(t, \rho)\,e^{-rt}\,dt - \Gamma(\rho)/r,$$

 and an equilibrium intensity $\rho_C$ of nonatomic marketmakers solves

$$\Gamma'(\rho_C) = r E\int_0^\infty \mu_m(t, \rho_C)(A - B)(t, \rho_C)\,e^{-rt}\,dt.$$

Then $\pi_M$ has a maximizer $\rho_M$; and there is $\bar r > 0$ such that for $r < \bar r$ and each $z \in [0, 1]$ there is a unique $\rho_C(z)$, with $\rho_C(0) = 0$, $\rho_C$ increasing in $z$, and $\rho_C(1)$ larger than every maximizer $\rho_M$.

## Depends on

- [Existence of search-and-bargaining equilibria from any initial mass distribution](search-and-bargaining-equilibria-from-any-initial-mass-distribution.md)

## Proof depends on

- [Existence of search-and-bargaining equilibria from any initial mass distribution](search-and-bargaining-equilibria-from-any-initial-mass-distribution.md)
- [Convergence of the investor-type masses to the steady state](convergence-of-investor-type-masses-to-the-steady-state.md)

## Proof route

A proof must establish: the monotonicity in $\rho$ of the steady-state value of $\mu_m(A - B)$; a uniform bound on its derivative for large $t$; the estimate showing that a small discount rate weights the steady state heavily; and the monotonicity in $z$, via the implicit function theorem and dominated convergence, with the sign of the derivative determined for all $t$ and not only at the steady state. The time-dependent prices rest on the equilibrium existence theorem.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 7, the profit functions (20), the first-order condition (21) and Theorem 5; Appendix, the proof of Theorem 5.
