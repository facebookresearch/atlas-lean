# Ni-Takagi theorem: least-energy boundary spikes of the shadow activator equation concentrate at points of maximal mean curvature

Least-energy solutions of the singularly perturbed Neumann problem $\varepsilon^2\Delta u - u + u^p = 0$, the shadow activator equation of Gierer–Meinhardt, form a single boundary spike that concentrates at a point of maximal mean curvature.

Let $\Omega \subset \mathbb{R}^n$, $n \ge 2$, be a bounded domain with smooth boundary, let $H$ denote the mean curvature of $\partial\Omega$ (positive on spheres), and let $1 < p < (n+2)/(n-2)$ ($1 < p < \infty$ if $n = 2$). For $\varepsilon > 0$ let $u_\varepsilon > 0$ be a least-energy solution of $\varepsilon^2\Delta u - u + u^p = 0$ in $\Omega$, $\partial_\nu u = 0$ on $\partial\Omega$, i.e. a mountain-pass critical point of $J_\varepsilon(u) = \int_\Omega \left( \tfrac12\varepsilon^2\lvert\nabla u\rvert^2 + \tfrac12 u^2 - \tfrac{1}{p+1}u_+^{p+1} \right) dx$ on $H^1(\Omega)$. Let $w$ be the positive radial ground state of $\Delta w - w + w^p = 0$ in $\mathbb{R}^n$ and $I(w)$ its energy.

**Theorem (Ni–Takagi 1991, 1993).** Under the hypotheses above there is $\varepsilon_0 > 0$ such that for $0 < \varepsilon < \varepsilon_0$ the function $u_\varepsilon$ has exactly one local maximum point $P_\varepsilon$ in $\overline{\Omega}$, it lies on $\partial\Omega$, $H(P_\varepsilon) \to \max_{\partial\Omega} H$ as $\varepsilon \to 0$, and with a constant $c_1 > 0$ depending only on $n$ and $p$

$$
J_\varepsilon(u_\varepsilon) = \varepsilon^n \left( \tfrac12 I(w) - c_1 \varepsilon \max_{\partial\Omega} H + o(\varepsilon) \right) \quad (\varepsilon \to 0) .
$$

The rescaled profile $u_\varepsilon(P_\varepsilon + \varepsilon y)$ converges to $w$ restricted to a half-space, which explains the leading term $\tfrac12 I(w)$.

## Depends on

None.

## Proof depends on

- [Mountain pass theorem](../../../../Analysis/convex-analysis-and-variations/mountain-pass-theorem/mountain-pass.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mountain-pass characterization and a priori bounds for least-energy solutions
2. Blow-up analysis: convergence of the rescaled solution to the half-space ground state
3. Second-order energy expansion in terms of boundary mean curvature and location of the peak

## Sources

- [W.-M. Ni and I. Takagi, *On the shape of least-energy solutions to a semilinear Neumann problem*, Comm. Pure Appl. Math. 44 (1991), 819-851](https://doi.org/10.1002/cpa.3160440705)
- [W.-M. Ni and I. Takagi, *Locating the peaks of least-energy solutions to a semilinear Neumann problem*, Duke Math. J. 70 (1993), 247-281](https://doi.org/10.1215/S0012-7094-93-07004-4)
