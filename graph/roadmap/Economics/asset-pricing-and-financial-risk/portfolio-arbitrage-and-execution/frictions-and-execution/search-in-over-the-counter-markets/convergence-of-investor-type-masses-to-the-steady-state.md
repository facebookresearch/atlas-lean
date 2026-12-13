# Convergence of the investor-type masses to the steady state

In the [investor-type mass dynamics](investor-type-mass-dynamics.md) with $\lambda, \rho, \lambda_u, \lambda_d > 0$ and $0 < s < 1$, from every initial condition $\mu(0) \in [0, 1]^4$ satisfying the two conservation constraints, the system has a unique solution, and $\mu(t)$ converges as $t \to \infty$ to the unique steady state.

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-mass-dynamics.md)

## Proof depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)
- [Over-the-counter steady state and fast-search limits with a large asset supply](over-the-counter-steady-state-with-large-asset-supply.md)

## Expansion

The proof proceeds in steps: the mass $\mu_l = \mu_{lo} + \mu_{ln}$ of low-type investors solves a linear equation and converges exponentially; $\dot\mu_{lo} = G(\mu_l, \mu_{lo})$ for an explicit $G$; and a comparison theorem for scalar ODEs (Birkhoff and Rota, *Ordinary Differential Equations*, p. 25) squeezes $\mu_{lo}$ between solutions with frozen $\mu_l$, which converge uniformly. A proof must also establish existence and uniqueness of the solution (the right-hand side is Lipschitz but not smooth, because of $\min\{\mu_{lo}, \mu_{hn}\}$), the invariance of $(0, 1)$, and the uniform convergence in the last step. Until these are in place, this page is not ready.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, read from an author-hosted copy in the journal layout: Section 2, Proposition 1 (convergence part); Appendix, the convergence argument in the proof of Proposition 1.
