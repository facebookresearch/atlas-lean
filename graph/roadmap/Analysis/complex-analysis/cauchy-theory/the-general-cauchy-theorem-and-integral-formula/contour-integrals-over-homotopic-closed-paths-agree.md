# Contour integrals over homotopic closed paths agree

Suppose $U \subset \mathbb{C}$ is [open](../../../../Topology/topological-spaces/topological-space.md), $f : U \to \mathbb{C}$ is [holomorphic](../cauchy-riemann-equations/holomorphic-function.md), and $\gamma_0$ and $\gamma_1$ are closed piecewise-$C^1$ paths $[0,1]\to U$ that are homotopic in $U$ as closed paths, that is, there is a continuous $H\colon[0,1]\times[0,1]\to U$ with $H(t,0)=\gamma_0(t)$, $H(t,1)=\gamma_1(t)$ and $H(0,s)=H(1,s)$ for all $s,t$. Then the contour integrals $\int_\gamma f(z)\,dz=\int_0^1 f(\gamma(t))\gamma'(t)\,dt$ over the two paths agree:

$$
\int_{\gamma_0} f(z) \, dz = \int_{\gamma_1} f(z) \, dz .
$$

## Depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Homotopic closed paths have equal winding numbers](homotopic-closed-paths-have-equal-winding-numbers.md)
- [Cauchy's theorem for cycles](sum-curve-integral-eq-zero.md)

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Corollary 4.5.7 (§4.5, p. 112).
