# Berestycki-Hamel-Roques theorem on biological invasions and spreading speeds in periodically fragmented environments

In periodically fragmented environments a species invades exactly when the periodic principal eigenvalue is negative, and it spreads in each direction at a speed computed from the minimal speeds of pulsating fronts.

Let $A(x)$ be a uniformly elliptic $C^{1,\alpha}$ matrix field and $\mu, \nu \in C^{0,\alpha}$ functions, all $(L_1, \dots, L_N)$-periodic, with $\nu > 0$. Consider $u_t = \nabla\cdot(A(x)\nabla u) + u(\mu(x) - \nu(x)u)$ in $\mathbb{R}^N$ and let $\lambda_1$ be the principal periodic eigenvalue of $-\nabla\cdot(A\nabla) - \mu$. For a unit vector $e$ let $c^*(e) = \min_{\lambda > 0} k_e(\lambda)/\lambda$, with $k_e(\lambda)$ the principal periodic eigenvalue of $\psi \mapsto e^{\lambda x\cdot e}\left( \nabla\cdot(A\nabla) + \mu \right)\left( e^{-\lambda x\cdot e}\psi \right)$.

**Theorem (Berestycki–Hamel–Roques 2005).** Under the hypotheses above: if $\lambda_1 \ge 0$ every bounded nonnegative solution tends to $0$; if $\lambda_1 < 0$ there is a unique positive periodic steady state $p$, solutions with nonnegative, nonzero, compactly supported data converge to $p$ locally uniformly, and in each direction $e$ they spread with speed

$$
w^*(e) = \inf_{e' \cdot e > 0} \frac{c^*(e')}{e \cdot e'} ,
$$

meaning $u(t, x + cte) \to 0$ for $c > w^*(e)$ and $u(t, x + cte) - p(x + cte) \to 0$ for $0 \le c < w^*(e)$, locally uniformly in $x$.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Moser parabolic Harnack inequality](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/moser-parabolic-harnack-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Persistence criterion through the periodic principal eigenvalue and uniqueness of the periodic steady state
2. Pulsating fronts and the minimal speeds c*(e)
3. Freidlin–Gärtner-type formula for the directional spreading speed

## Sources

- [H. Berestycki, F. Hamel and L. Roques, *Analysis of the periodically fragmented environment model: II—biological invasions and pulsating travelling fronts*, J. Math. Pures Appl. 84 (2005), 1101-1146](https://doi.org/10.1016/j.matpur.2004.10.006)
