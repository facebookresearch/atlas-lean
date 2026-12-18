# Bertsch-Hilhorst-Izuhara-Mimura theorem on segregation in a parabolic-hyperbolic contact-inhibition model of tumour and normal cells

In a cross-diffusion model of contact inhibition between tumour and normal cells, initially segregated populations stay segregated for all time, separated by a sharp interface, and the total density follows a porous-medium-type equation.

Let $F, G$ be smooth functions and consider on $\mathbb{R}$ (or a bounded interval with no-flux conditions) $u_t = (u(u + v)_x)_x + uF(u, v)$, $v_t = (v(u + v)_x)_x + vG(u, v)$ for tumour and normal cell densities $u, v \ge 0$. Assume the initial data are segregated: $u_0, v_0 \ge 0$ bounded with $u_0v_0 = 0$, $u_0 > 0$ on $(-\infty, \gamma_0)$ and $v_0 > 0$ on $(\gamma_0, \infty)$ for some interface $\gamma_0$.

**Theorem (Bertsch–Hilhorst–Izuhara–Mimura 2012).** Under the hypotheses above there is a global weak solution and a continuous interface $\gamma(t)$ with $\gamma(0) = \gamma_0$ such that for all $t \ge 0$

$$
u(t, x)\,v(t, x) = 0, \qquad u(t, \cdot) > 0 \text{ on } (-\infty, \gamma(t)), \quad v(t, \cdot) > 0 \text{ on } (\gamma(t), \infty) ,
$$

and $w = u + v$ solves $w_t = (ww_x)_x + uF + vG$ in the weak sense; the populations move with the common velocity $-(u + v)_x$, so contact inhibition prevents mixing.

## Depends on

None.

## Proof depends on

- [Aubin–Lions–Simon compactness theorem](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cross-diffusion contact-inhibition system and the equation for the total density
2. Lagrangian mass coordinates and the hyperbolic equation for the population ratio
3. Existence of segregated weak solutions and interface dynamics

## Sources

- [M. Bertsch, D. Hilhorst, H. Izuhara and M. Mimura, *A nonlinear parabolic-hyperbolic system for contact inhibition of cell-growth*, Differ. Equ. Appl. 4 (2012), 137-157](https://doi.org/10.7153/dea-04-09)
