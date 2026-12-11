# Lax–Hopf formula and inf-morphism property for Moskowitz traffic counts

The Barron–Jensen/Frankowska solution of the Moskowitz Hamilton–Jacobi equation with prescribed values on a set $\mathcal{D}$ is the Lax–Hopf infimum built from the convex transform of the fundamental diagram; it attains the data exactly when the data are compatible, and it is an inf-morphism in the data.

Let $f : [0, \rho_{\max}] \to [0, f_{\max}]$ be continuous and concave with $f(0) = f(\rho_{\max}) = 0$, free-flow slope $v_{\mathrm{free}} = f'_+(0) > 0$ and jam wave speed $-w_{\mathrm{jam}} = f'_-(\rho_{\max}) < 0$. Define its **convex transform** for $u \in [-w_{\mathrm{jam}}, v_{\mathrm{free}}]$ by

$$
\varphi^*(u) = \sup_{\rho \in [0, \rho_{\max}]} \bigl(f(\rho) - u\, \rho\bigr),
$$

and $\varphi^*(u) = +\infty$ outside $[-w_{\mathrm{jam}}, v_{\mathrm{free}}]$; it is convex as a supremum of affine functions of $u$. Let $\mathcal{D} \subseteq \mathbb{R} \times [0, T]$ be closed and let $c : \mathcal{D} \to \mathbb{R} \cup \{+\infty\}$ be lower semicontinuous (initial, boundary and internal value conditions). The **Lax–Hopf candidate** is

$$
N_c(x, t) = \inf_{\substack{(y, s) \in \mathcal{D},\; s \le t \\ x - y \in [-w_{\mathrm{jam}}(t - s),\, v_{\mathrm{free}}(t - s)]}} \left(c(y, s) + (t - s)\, \varphi^*\!\left(\frac{x - y}{t - s}\right)\right),
$$

where a term with $s = t$ equals $c(x, t)$ if $y = x$ and $+\infty$ otherwise; in particular $N_c \le c$ on $\mathcal{D}$. Then:

1. (**Variational representation.**) $N_c$ is a Barron–Jensen/Frankowska solution of $\partial_t N - f(-\partial_x N) = 0$. If $c$ satisfies the **compatibility condition** $N_c \ge c$ on $\mathcal{D}$ (equivalently $N_c = c$ on $\mathcal{D}$; no over-constrained data), then $N_c$ is the unique Barron–Jensen/Frankowska solution attaining $c$ on $\mathcal{D}$.
2. (**Inf-morphism property.**) If $c = \min_{j \in J} c_j$ is the pointwise minimum of finitely many lower semicontinuous value conditions $c_j$ (for instance initial, upstream, downstream and internal ones), then

    $$
    N_c(x, t) = \min_{j \in J} N_{c_j}(x, t) \qquad \text{for all } (x, t).
    $$

## Depends on

- [Moskowitz cumulative-count Hamilton–Jacobi formulation of LWR traffic](moskowitz-cumulative-count-hamilton-jacobi-formulation.md)
- [The Hopf–Lax formula](../../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md)
- [Fenchel conjugate](../../../convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

- [Moskowitz cumulative-count Hamilton–Jacobi formulation of LWR traffic](moskowitz-cumulative-count-hamilton-jacobi-formulation.md)
- [The Hopf–Lax formula](../../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md)
- [Fenchel conjugate](../../../convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)

## Sources

- [C. G. Claudel and A. M. Bayen, Lax–Hopf based incorporation of internal boundary conditions into Hamilton–Jacobi equation. Part I: Theory, *IEEE Trans. Automat. Control* 55 (2010), 1142–1157](https://doi.org/10.1109/TAC.2010.2041976), Definition 2.2 (convex transform), Theorem 3.1 (generalized Lax–Hopf formula), Proposition 4.1 (inf-morphism property, for a finite set of value conditions), Theorem 4.8 (Barron–Jensen/Frankowska solution) and Section VI (compatibility conditions, Theorems 6.2 and 6.4).
- [J.-P. Aubin, A. M. Bayen, and P. Saint-Pierre, Dirichlet problems for some Hamilton–Jacobi equations with inequality constraints, *SIAM J. Control Optim.* 47 (2008), 2348–2380](https://doi.org/10.1137/060659569), Theorem 5.1 and Corollary 5.2 (the explicit Lax–Hopf formula, in the hypograph convention).
