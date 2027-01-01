# Diffuse stress identity for the Allen–Cahn energy

Let $n\ge 2$, $\varepsilon>0$, $F\colon\mathbb R\to[0,\infty)$ be continuously differentiable, and $u\in C^2(\mathbb R^n)$ have $\nabla u\ne 0$ almost everywhere with respect to Lebesgue measure $dx$. Set $d\mu=(\varepsilon|\nabla u|^2/2+F(u)/\varepsilon)\,dx$, $\xi=\xi_\varepsilon[u]$, and $\nu=\nabla u/|\nabla u|$ wherever $\nabla u\ne 0$; values on the exceptional null set do not affect the integrals. Let $I$ be the identity matrix, $\nu\otimes\nu$ the matrix with entries $\nu_i\nu_j$, and $A:B=\sum_{i,j=1}^n A_{ij}B_{ij}$. For every continuously differentiable, compactly supported vector field $Y\colon\mathbb R^n\to\mathbb R^n$ with Jacobian $DY$,

$$
\int_{\mathbb R^n}\varepsilon\left(-\Delta u+\varepsilon^{-2}F'(u)\right)\nabla u\cdot Y\,dx
=-\int_{\mathbb R^n}(I-\nu\otimes\nu):DY\,d\mu
+\int_{\mathbb R^n}(\nu\otimes\nu):DY\,d\xi.
$$

The Laplacian $\Delta$ is the sum of the spatial second derivatives.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Allen–Cahn discrepancy measure](allen-cahn-discrepancy-measure.md)

## Proof depends on

None.

## Sources

- T. Ilmanen, "Convergence of the Allen–Cahn equation to Brakke's motion by mean curvature", Journal of Differential Geometry 38(2) (1993), 417–461, doi:10.4310/jdg/1214454300, Section 2, equation (2), p. 427.
