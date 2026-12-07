# The geodesic flow on the flat two-torus is not Anosov

On the flat $2$-torus $\mathbb{T}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$ of constant Gaussian curvature $K \equiv 0$, the differential $d\varphi_t$ of the unit geodesic flow on $S\mathbb{T}^2 \cong \mathbb{T}^2 \times S^1$ has all eigenvalues equal to $1$ and grows only linearly in $|t|$, so the flow admits no Anosov hyperbolic splitting.

Let $\mathbb{T}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$ carry the flat Euclidean metric $g = dx_1^2 + dx_2^2$ ($K \equiv 0$). Its unit tangent bundle is $S\mathbb{T}^2 \cong \mathbb{T}^2 \times S^1$ with coordinates $(x_1, x_2, \theta) \in (\mathbb{R}/2\pi\mathbb{Z})^3$, geodesic vector field $X = \cos\theta\,\partial_{x_1} + \sin\theta\,\partial_{x_2}$, and unit geodesic flow

$$
\varphi_t(x_1, x_2, \theta) = (x_1 + t\cos\theta,\ x_2 + t\sin\theta,\ \theta) \qquad (t \in \mathbb{R}).
$$

**Lemma (Hypothesis-removal check: absence of hyperbolicity).** In the global orthonormal frame $(\partial_{x_1}, \partial_{x_2}, \partial_\theta)$ of $T(S\mathbb{T}^2)$, the differential of $\varphi_t$ is the unipotent shear matrix

$$
d\varphi_t(x, \theta) = \begin{pmatrix} 1 & 0 & -t\sin\theta \\ 0 & 1 & t\cos\theta \\ 0 & 0 & 1 \end{pmatrix}.
$$

Consequently, for every $(x, \theta) \in S\mathbb{T}^2$, every nonzero $v \in T_{(x,\theta)}(S\mathbb{T}^2)$, and all $t \in \mathbb{R}$, one has $|d\varphi_t(x, \theta) v| \le (1 + |t|)|v|$ and $|d\varphi_t(x, \theta) v| \ge (1 + |t|)^{-1}|v|$, so all Lyapunov exponents vanish and no continuous $d\varphi_t$-invariant splitting $E_0 \oplus E_s \oplus E_u$ with exponential contraction and expansion exists.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)
- [Sectional curvature](../../../../Geometry/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, §1.4 and §17.6, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999, Chapter 1, [DOI: 10.1007/978-1-4612-1600-1](https://doi.org/10.1007/978-1-4612-1600-1).
