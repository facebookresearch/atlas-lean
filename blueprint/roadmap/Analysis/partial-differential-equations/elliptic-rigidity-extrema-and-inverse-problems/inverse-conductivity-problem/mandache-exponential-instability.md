# Mandache's exponential instability theorem

Logarithmic stability for Calderón's problem is optimal on infinite-dimensional smoothness balls: on the unit ball $B \subset \mathbb{R}^d$ ($d \ge 2$), there exist pairs of uniformly $C^m$-bounded conductivities separated by $\varepsilon$ in $L^\infty$ whose Dirichlet-to-Neumann maps differ by at most $\exp(-\varepsilon^{-1/(\beta m)})$.

**Theorem (Mandache, 2001).** Let $d \ge 2$, let $B = B(0, 1) \subset \mathbb{R}^d$ be the open unit ball, let $m \ge 1$ be an integer, and let $\beta > (2d - 1)/d$. There exists $\varepsilon_0 > 0$ (depending on $d, m, \beta$) such that for every $\varepsilon \in (0, \varepsilon_0)$ there exist smooth conductivities $\gamma_1, \gamma_2 \in C^\infty(\overline{B})$ agreeing with $1$ outside $B(0, 1/2)$, bounded uniformly in $C^m(\overline{B})$ with $1/2 \le \gamma_j \le 2$, and satisfying

$$
\|\gamma_1 - \gamma_2\|_{L^\infty(B)} \ge \varepsilon \qquad \text{and} \qquad \|\Lambda_{\gamma_1} - \Lambda_{\gamma_2}\|_{H^{1/2}(\partial B) \to H^{-1/2}(\partial B)} \le \exp\!\bigl(-\varepsilon^{-1/(\beta m)}\bigr).
$$

Consequently, no Hölder or Lipschitz stability estimate can hold for Calderón's problem on infinite-dimensional $C^m$ or $H^s$ balls.

## Expansion

Decompose Mandache's proof into three modular steps: (1) an $\varepsilon$-capacity (packing) lower bound constructing $\exp(c \varepsilon^{-d/m})$ conductivities supported in $B(0, 1/2)$ bounded in $C^m$ and pairwise separated by $\varepsilon$ in $L^\infty$; (2) an $\eta$-covering upper bound for the image of $\gamma \mapsto \Lambda_\gamma - \Lambda_1$ in $\mathcal{B}(H^{1/2}(\partial B), H^{-1/2}(\partial B))$ derived from the exponential decay $2^{-l}$ of interior-to-boundary spherical-harmonic matrix entries; and (3) a pigeonhole comparison of the two entropies forcing two distinct conductivities to have exponentially close Dirichlet-to-Neumann maps.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md)

## Sources

- N. Mandache, [*Exponential instability in an inverse problem for the Schrödinger equation*](https://doi.org/10.1088/0266-5611/17/5/313), Inverse Problems 17(5) (2001), 1435–1444: Theorems 1 and 2.
