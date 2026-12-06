# Intrinsic well-posedness and renormalization of the 1D KPZ equation

Smoothly mollifying space-time white noise $\xi_\varepsilon$ in the 1D KPZ equation with an explicit diverging counterterm $C_\varepsilon \sim c / \varepsilon$ produces solutions $h_\varepsilon$ that converge in probability to the Cole–Hopf solution.

Consider the 1D KPZ equation on the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with regular initial condition $h_0 \in C^{\alpha}(\mathbb{T})$ ($\alpha > 0$), and let $\xi_\varepsilon = \rho_\varepsilon * \xi$ be a symmetric spatial (or space-time) mollification of space-time white noise at scale $\varepsilon > 0$. Then there exist deterministic renormalization constants $C_\varepsilon \to \infty$ (diverging as $\varepsilon^{-1}$ for spatial mollification) and a finite constant $c_0$ depending on the mollifier such that the solutions $h_\varepsilon$ (classical PDE solutions for smooth space-time mollification, or mild SPDE solutions for spatial-only mollification) to

$$
\partial_t h_\varepsilon = \frac{1}{2}\partial_{xx} h_\varepsilon + \frac{1}{2}\bigl((\partial_x h_\varepsilon)^2 - C_\varepsilon\bigr) + \xi_\varepsilon, \qquad h_\varepsilon(0, \cdot) = h_0,
$$

converge in probability in $C([0, T] \times \mathbb{T})$ as $\varepsilon \downarrow 0$ to $h(t, x) + c_0 t$, where $h = \log Z$ is the Cole–Hopf solution (and the intrinsic limit is independent of the Cole–Hopf transform via rough paths or regularity structures).

## Depends on

- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)
- [Wiener chaos expansion and Mueller strict positivity for the multiplicative SHE](mueller-strict-positivity-and-she-chaos-expansion.md)

## Expansion

Decompose Hairer's intrinsic KPZ theory into four milestones:
1. **Model / tree-indexed stochastic objects:** construct the renormalized rough/model enhancements of the linear stochastic heat solution $\Psi = \partial_t^{-1} \xi$ and its Wick-renormalized nonlinear products up to homogeneity $0$.
2. **Modelled distributions and Schauder reconstruction:** establish Hairer's reconstruction theorem and Schauder estimate for the heat kernel on modelled distributions.
3. **Local fixed-point solution:** solve the lifted abstract KPZ equation via Banach contraction in modelled-distribution space.
4. **Identification with Cole–Hopf:** apply the smooth chain rule to $e^{h_\varepsilon}$ and pass to the $\varepsilon \downarrow 0$ limit to match $\log Z$ and obtain global existence.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, Theorem 1.1, [Annals](https://doi.org/10.4007/annals.2013.178.2.4).
- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, [Springer](https://doi.org/10.1007/s00222-014-0505-4).
