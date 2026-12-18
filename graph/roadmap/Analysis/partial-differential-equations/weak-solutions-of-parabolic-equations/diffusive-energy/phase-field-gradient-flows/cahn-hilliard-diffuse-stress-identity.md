# Diffuse stress identity for the Cahn–Hilliard chemical potential

Let $d\in\{2,3\}$, let $\Omega\subset\mathbb R^d$ be a bounded smooth domain with outward unit normal $\nu$, and let $0<\varepsilon\le1$. For a smooth real function $u$ on $\overline\Omega$ with $\partial_\nu u=0$, set $F(r)=(r^2-1)^2/4$, $v=-\varepsilon\Delta u+\varepsilon^{-1}F'(u)$, and $e_\varepsilon(u)=\varepsilon|\nabla u|^2/2+\varepsilon^{-1}F(u)$. For every $Y\in C^1(\overline\Omega;\mathbb R^d)$ tangent to the boundary, meaning $Y\cdot\nu=0$ there,

$$
\int_\Omega v\,Y\cdot\nabla u\,dx=-\int_\Omega DY:\bigl(e_\varepsilon(u)I-\varepsilon\nabla u\otimes\nabla u\bigr)\,dx.
$$

Here $I$ is the $d\times d$ identity, $(DY)_{ij}=\partial_jY_i$, $(\nabla u\otimes\nabla u)_{ij}=\partial_i u\,\partial_j u$, and $A:B=\sum_{i,j=1}^d A_{ij}B_{ij}$.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)

## Proof depends on

None.

## Sources

- X. Chen, "Global asymptotic limit of solutions of the Cahn–Hilliard equation", Journal of Differential Geometry 44(2) (1996), 262–311, doi:10.4310/jdg/1214458973, Section 3.3, equation (3.7) with the boundary term zero, p. 279.
