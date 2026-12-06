# Timelike Raychaudhuri equation and focal-point bound

Along a hypersurface-orthogonal unit timelike geodesic congruence in an $n$-dimensional spacetime satisfying $\operatorname{Ric}(u, u) \ge 0$, negative initial expansion $\theta_0 < 0$ forces a focal point within proper time $(n-1)/|\theta_0|$.

Let $(M, g)$ be a smooth time-oriented Lorentzian manifold of dimension $n \ge 2$ and signature $(-, +, \dots, +)$. Let $U \subseteq M$ be an open region foliated by a smooth congruence of unit-speed future-directed timelike geodesics with tangent vector field $u$ ($g(u, u) = -1$, $\nabla_u u = 0$) that is hypersurface-orthogonal (so its vorticity tensor $\omega_{ab}$ vanishes identically).

Define the $(n-1)$-dimensional orthogonal projection tensor $h_{ab} = g_{ab} + u_a u_b$, the expansion scalar $\theta = \nabla_a u^a$, and the symmetric trace-free shear tensor

$$
\sigma_{ab} = h_a{}^c h_b{}^d \nabla_c u_d - \frac{\theta}{n - 1}\,h_{ab},
$$

which satisfies $\sigma_{ab} \sigma^{ab} \ge 0$ because $h$ is positive definite on $u^\perp$.

**Theorem (Timelike Raychaudhuri equation and focusing).**

1. Along every geodesic of the congruence parametrized by proper time $\tau$,

$$
\frac{d\theta}{d\tau} = -\frac{1}{n - 1}\,\theta^2 - \sigma_{ab}\sigma^{ab} - \operatorname{Ric}(u, u).
$$

2. Assume the **timelike convergence condition** $\operatorname{Ric}(v, v) \ge 0$ holds for every timelike vector $v$ (under the Einstein equations without cosmological constant in dimension $4$, this is equivalent to the strong energy condition $(T_{ab} - \frac{1}{2} T g_{ab})v^a v^b \ge 0$). Then $\frac{d\theta}{d\tau} \le -\frac{1}{n-1}\theta^2$.
3. Consequently, if $\theta(\tau_0) = \theta_0 < 0$ along a geodesic of the congruence, then $\theta(\tau)$ cannot remain finite past $\tau_0 + (n - 1)/|\theta_0|$; if the geodesic extends to that proper time, it must encounter a focal point to the orthogonal spacelike hypersurface at or before $\tau_0 + (n - 1)/|\theta_0|$.

## Remarks

Hawking–Ellis (4.26) and Wald (9.2.11) state the equation in dimension $4$, with the term $\frac{1}{3}\theta^2$ and the focal bound $3/|\theta_0|$. The form above for every dimension $n$, with $\frac{1}{n-1}\theta^2$ and $(n - 1)/|\theta_0|$, is derived here by the same computation, since $h$ has trace $n - 1$; it is a generalisation of the cited statements.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)

## Sources

- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 4, §4.1, eq. (4.26) and Proposition 4.4.3 (timelike Raychaudhuri identity and focal-point bound).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 9, §9.2, eq. (9.2.11) and Lemma 9.2.1 (timelike congruence focusing).
- B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Pure and Applied Mathematics 103, Academic Press, 1983 (ISBN 978-0-12-526740-3)., Chapter 10, Proposition 10.37 (focal points along normal timelike geodesics).
