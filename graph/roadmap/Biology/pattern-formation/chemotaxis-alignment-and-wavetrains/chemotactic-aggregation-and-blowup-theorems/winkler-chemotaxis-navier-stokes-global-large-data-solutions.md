# Winkler's theorem on global large-data classical solutions of the two-dimensional chemotaxis-Navier-Stokes system

The chemotaxis–Navier–Stokes model of aerobic bacteria swimming in a fluid drop has a unique global classical solution for arbitrarily large data in two dimensions, under natural structure conditions on sensitivity and consumption.

Let $\Omega \subset \mathbb{R}^2$ be a bounded convex domain with smooth boundary and $\kappa \in \mathbb{R}$. Consider $n_t + u\cdot\nabla n = \Delta n - \nabla\cdot(n\chi(c)\nabla c)$, $c_t + u\cdot\nabla c = \Delta c - nf(c)$, $u_t + \kappa(u\cdot\nabla)u = \Delta u + \nabla P + n\nabla\phi$, $\nabla\cdot u = 0$, with $\partial_\nu n = \partial_\nu c = 0$ and $u = 0$ on $\partial\Omega$, where $\phi \in W^{1,\infty}(\Omega)$, $\chi, f \in C^2([0, \infty))$, $\chi > 0$, $f(0) = 0$, $f > 0$ on $(0, \infty)$, and $(f/\chi)' > 0$, $(f/\chi)'' \le 0$, $(\chi f)' \ge 0$. Let the initial data be regular with $n_0, c_0 \ge 0$ and $u_0$ divergence free.

**Theorem (Winkler 2012).** Under the hypotheses above the problem has a unique global classical solution $(n, c, u, P)$ (with $P$ unique up to constants), and for every $T > 0$

$$
\sup_{0 < t < T} \left( \lVert n(t) \rVert_{L^\infty(\Omega)} + \lVert c(t) \rVert_{W^{1,\infty}(\Omega)} + \lVert u(t) \rVert_{L^\infty(\Omega)} \right) < \infty .
$$

In three dimensions the analogous chemotaxis–Stokes system ($\kappa = 0$) has global weak solutions. The key is an energy-type functional combining $\int n\log n$, a weighted gradient term of $c$ and the fluid energy.

## Depends on

None.

## Proof depends on

- [Gagliardo–Nirenberg interpolation inequality](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)
- [Aubin–Lions–Simon compactness theorem](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Coupled chemotaxis–fluid model with oxygen consumption and its local theory
2. Entropy-type functional under the structure conditions on chi and f
3. Regularity bootstrap to global classical solutions in two dimensions

## Sources

- [M. Winkler, *Global Large-Data Solutions in a Chemotaxis-(Navier–)Stokes System Modeling Cellular Swimming in Fluid Drops*, Comm. Partial Differential Equations 37 (2012), 319-351](https://doi.org/10.1080/03605302.2011.591865)
