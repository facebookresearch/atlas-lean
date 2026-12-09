# Timelike Raychaudhuri equation and focal-point bound

Along a hypersurface-orthogonal unit timelike geodesic congruence in a `$4$`-dimensional spacetime satisfying `$\operatorname{Ric}(u, u) \ge 0$`, negative initial expansion `$\theta_0 < 0$` forces a focal point within proper time `$3/|\theta_0|$`, provided the normal geodesic extends smoothly to that proper time and satisfies the same Ricci bound throughout the extension interval.

Let `$(M, g)$` be a smooth time-oriented Lorentzian manifold without boundary of dimension `$4$` and signature `$(-, +, \dots, +)$`. Let `$U \subseteq M$` be an open region foliated by a smooth congruence of unit-speed future-directed timelike geodesics with tangent vector field `$u$` (`$g(u, u) = -1$`, `$\nabla_u u = 0$`) that is hypersurface-orthogonal (so its vorticity tensor `$\omega_{ab}$` vanishes identically). For this unit geodesic field, hypersurface orthogonality is expressed by `$g(\nabla_v u,w)=g(\nabla_w u,v)$` for all tangent vectors `$v,w$` at points of `$U$`.

Define the `$3$`-dimensional orthogonal projection tensor `$h_{ab} = g_{ab} + u_a u_b$`, the expansion scalar `$\theta = \nabla_a u^a$`, and the symmetric trace-free shear tensor

$$
\sigma_{ab} = h_a{}^c h_b{}^d \nabla_c u_d - \frac{\theta}{3}\,h_{ab},
$$

which satisfies `$\sigma_{ab} \sigma^{ab} \ge 0$` because `$h$` is positive definite on `$u^\perp$`. The associated vector projection is `$P(v)=v+g(u,v)u$`, and `$\theta=\operatorname{tr}(v\mapsto\nabla_v u)$`. Choose any pointwise orthonormal spatial frame `$e_1,e_2,e_3$` of `$u^\perp$`, satisfying `$g(e_i,e_j)=\delta_{ij}$`. In this frame, `$\sigma(v,w)=g(\nabla_{P(v)}u,P(w))-\frac{\theta}{3}h(v,w)$`, `$\sigma_{ab}\sigma^{ab}=\sum_{i,j=1}^3\sigma(e_i,e_j)^2$`, and `$\sum_{i=1}^3\sigma(e_i,e_i)=0$`.

**Theorem (Timelike Raychaudhuri equation and focusing).**

1. Along every smooth geodesic of the congruence on an open parameter set `$s\subseteq\mathbb R$`, parametrized by proper time `$\tau$`, with `$\gamma(s)\subseteq U$` and `$\gamma'=u\circ\gamma$`, at every `$\tau\in s$`,

$$
\frac{d\theta}{d\tau} = -\frac{1}{3}\,\theta^2 - \sigma_{ab}\sigma^{ab} - \operatorname{Ric}(u, u).
$$

2. Assume the **timelike convergence condition** `$\operatorname{Ric}(v, v) \ge 0$` holds for every timelike vector `$v$` (under the Einstein equations without cosmological constant, this is equivalent to the strong energy condition `$(T_{ab} - \frac{1}{2} T g_{ab})v^a v^b \ge 0$`). Then `$\frac{d\theta}{d\tau} \le -\frac{1}{3}\theta^2$`. More generally, this inequality and the following regular-interval bound require only `$\operatorname{Ric}(u,u)\ge0$` along the integral curve. In the Einstein-equation parenthesis, write `$T(v,w)=g(Av,w)$`, `$T=\operatorname{tr}A$`, and assume `$\operatorname{Ric}(v,w)=8\pi(T(v,w)-\frac12Tg(v,w))$` for every tangent `$v,w$`.

3. Consequently, if `$\theta(\tau_0) = \theta_0 < 0$` along a geodesic of the congruence, then every closed interval `$[\tau_0,b]\subseteq s$` on which the congruence remains regular satisfies `$b-\tau_0<3/|\theta_0|$`; thus `$\theta(\tau)$` cannot remain finite and regular through `$\tau_0 + 3/|\theta_0|$`. If the geodesic extends smoothly as a unit future-directed timelike geodesic on `$[\tau_0,\tau_0+3/|\theta_0|]$`, under timelike convergence or just `$\operatorname{Ric}(\gamma',\gamma')\ge0$` throughout that interval, it must encounter a focal point to the orthogonal spacelike hypersurface at or before `$\tau_0 + 3/|\theta_0|$`.

Here focality to the local orthogonal spacelike hypersurface through `$\gamma(\tau_0)$` is characterized by smooth fields `$J,J'$` along the normal geodesic satisfying `$D_\tau J=J'$`, `$D_\tau J'=-R(J,\gamma')\gamma'$`, `$J(\tau_0)\ne0$`, `$g(\gamma'(\tau_0),J(\tau_0))=0$`, `$J'(\tau_0)=\nabla_{J(\tau_0)}u$`, and `$J(t)=0$` for some `$t\in(\tau_0,\tau_0+3/|\theta_0|]$`. The curvature convention is `$R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_XZ-\nabla_{[X,Y]}Z$`, with `$\operatorname{Ric}(v,w)=\operatorname{tr}(z\mapsto R(z,v)w)$`.

The Jacobi equations are written in metric-dual form: for every vector field `$W$` differentiable at the tested point,
`$\frac{d}{d\tau}g(J,W)=g(J',W)+g(J,\nabla_{\gamma'}W)$` and
`$\frac{d}{d\tau}g(J',W)=-g(R(J,\gamma')\gamma',W)+g(J',\nabla_{\gamma'}W)$`.
On the closed extension interval, the geodesic equation is written as `$\frac{d}{d\tau}g(\gamma',W)=g(\gamma',\nabla_{\gamma'}W)$`, together with the velocity link. These derivative conditions are within the interval, one-sided at its endpoints.

## Expansion

Statement prerequisites:

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)

Proof prerequisites:

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md)

## Sources

- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973. https://doi.org/10.1017/CBO9780511524646, Chapter 4, §4.1, eq. (4.26) and Proposition 4.4.3 (timelike Raychaudhuri identity and focal-point bound).
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984. https://doi.org/10.7208/chicago/9780226870373.001.0001, Chapter 9, §9.2, eq. (9.2.11) and Lemma 9.2.1 (timelike congruence focusing).
- B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Pure and Applied Mathematics 103, Academic Press, 1983 (ISBN 978-0-12-526740-3), Chapter 10, Proposition 10.37 (focal points along normal timelike geodesics).
