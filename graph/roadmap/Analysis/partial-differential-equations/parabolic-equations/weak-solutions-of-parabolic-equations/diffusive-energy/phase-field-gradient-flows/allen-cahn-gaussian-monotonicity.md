# Gaussian monotonicity identity for diffuse Allen–Cahn energy

Fix $n\ge 2$ and $\varepsilon>0$. Let $F(a)=(a^2-1)^2/4$ and let $u$ be a smooth real-valued solution of $u_t=\Delta u-\varepsilon^{-2}F'(u)$ on $\mathbb R^n\times(0,\infty)$, where $\Delta$ is the spatial Laplacian. Assume that $u$ and its first two spatial derivatives are bounded on $\mathbb R^n\times[a,b]$ for every $0<a<b<\infty$, and that $\nabla_x u(\cdot,t)\ne 0$ almost everywhere for each $t>0$. Write $d\mu_t=(\varepsilon|\nabla_x u(\cdot,t)|^2/2+F(u(\cdot,t))/\varepsilon)\,dx$ and $\xi_t=\xi_\varepsilon[u(\cdot,t)]$. For any $y\in\mathbb R^n$ and $s>0$, define the codimension-one backward Gaussian for $0<t<s$ by

$$
\rho_{y,s}(x,t)=(4\pi(s-t))^{-(n-1)/2}\exp\!\left(-\frac{|x-y|^2}{4(s-t)}\right).
$$

For every $0<t<s$, writing $\rho=\rho_{y,s}$ and taking all spatial integrals over $\mathbb R^n$, one has

$$
\frac{d}{dt}\int \rho(x,t)\,d\mu_t(x)
=-\int \varepsilon\rho(x,t)\left(u_t(x,t)-\frac{(x-y)\cdot\nabla_x u(x,t)}{2(s-t)}\right)^2 dx
+\frac{1}{2(s-t)}\int \rho(x,t)\,d\xi_t(x).
$$

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Allen–Cahn discrepancy measure](allen-cahn-discrepancy-measure.md)

## Proof depends on

- [Diffuse stress identity for the Allen–Cahn energy](allen-cahn-diffuse-stress-identity.md)

## Sources

- T. Ilmanen, "Convergence of the Allen–Cahn equation to Brakke's motion by mean curvature", Journal of Differential Geometry 38(2) (1993), 417–461, doi:10.4310/jdg/1214454300, Sections 3.1–3.3, pp. 428–430.
