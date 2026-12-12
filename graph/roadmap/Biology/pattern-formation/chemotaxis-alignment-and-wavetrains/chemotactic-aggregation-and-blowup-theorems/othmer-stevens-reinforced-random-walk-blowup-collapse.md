# Othmer-Stevens theorem on aggregation, blowup and collapse in taxis equations from reinforced random walks

Continuum limits of reinforced random walks give taxis equations $p_t = D\nabla\cdot(p\nabla\log(p/\tau(w)))$; depending on the sensitivity $\tau$ and the kinetics of $w$, solutions exist globally, aggregate and blow up, or collapse.

Let $p(x, t)$ be the walker density and $w(x, t)$ a non-diffusing control species on a bounded interval or in $\mathbb{R}^n$, obtained as the parabolic scaling limit of a lattice walk whose jump rates depend on $w$ at the target sites. The limit system is $p_t = D\nabla\cdot\left( p\nabla\log(p/\tau(w)) \right)$, $w_t = R(p, w)$ with $D > 0$, a positive $C^2$ sensitivity function $\tau$ and $C^1$ kinetics $R$, with no-flux boundary conditions on bounded domains.

**Theorem (Othmer–Stevens 1997).** Under the hypotheses above the following behaviours all occur, each realized by explicit classes of $\tau$ and $R$ and corresponding exact solutions in the source: (i) global smooth solutions converging to a steady state; (ii) finite-time blow-up of $p$ (aggregation) at a point; (iii) collapse, in which $p$ tends to zero locally. Along smooth solutions on bounded domains the walker mass is conserved:

$$
\frac{d}{dt}\int_\Omega p(x, t)\,dx = 0 .
$$

The classification depends on how fast $\tau(w)$ grows as $w$ is produced by the walkers; it explains how taxis toward a non-diffusing signal can produce either aggregation or dispersal.

## Depends on

None.

## Proof depends on

- [Analytic semigroup generation by smooth uniformly elliptic Dirichlet operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/elliptic-operator-generates-analytic-semigroup.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Master equation of the reinforced random walk and its parabolic scaling limit
2. Transformed forms of the taxis equation for classes of sensitivity functions
3. Explicit solutions exhibiting global existence, blow-up and collapse

## Sources

- [H. G. Othmer and A. Stevens, *Aggregation, Blowup, and Collapse: The ABC's of Taxis in Reinforced Random Walks*, SIAM J. Appl. Math. 57 (1997), 1044-1081](https://doi.org/10.1137/S0036139995288976)
