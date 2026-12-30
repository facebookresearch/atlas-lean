# One-sided decay and the tangent and normal spaces along a homoclinic orbit

Let $f$ be a smooth autonomous vector field on $\mathbb R^2$ with a hyperbolic saddle $p$. Let $\gamma$ be a nonconstant solution of $\dot x=f(x)$ tending to $p$ in both time directions. Fix $s\in\mathbb R$ and set $A(t)=Df(\gamma(t))$.

Write $T^+(s)$ and $T^-(s)$ for the tangent spaces at $\gamma(s)$ to the immersed stable and unstable manifolds of $p$, respectively, viewed as subspaces of the plane. Their Euclidean orthogonal complements are the corresponding normal spaces. Then

$$
\begin{aligned}
T^\pm(s)&=\{v(s):\dot v=A(t)v,\ \lim_{t\to\pm\infty}v(t)=0\},\\
T^\pm(s)^\perp&=\{w(s):\dot w=-A(t)^{\mathsf T}w,\ \lim_{t\to\pm\infty}w(t)=0\}.
\end{aligned}
$$

Here $\mathsf T$ denotes transpose. In each row the solutions are defined on $\mathbb R$, but the limit is required only at the indicated end: forward for $+$ and backward for $-$.

## Depends on

- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Stable set of a point](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/stable-set.md)
- [Unstable set of a point](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/unstable-set.md)
- [Immersions](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/immersions/immersion/immersion.md)
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Differentiability in the initial point](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [Fundamental matrix of a linear system](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Dimension of the orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)

## Expansion

Attach the local stable and unstable graphs at the saddle and their transport along the orbit. Separate the characterization of tangent vectors from the corresponding assertion for the adjoint equation.

## Sources

- Ale Jan Homburg and Björn Sandstede, [*Homoclinic and Heteroclinic Bifurcations in Vector Fields*](https://bjornsandstede.com/papers/Survey_Homoclinic_Bifurcations.pdf#page=6), *Handbook of Dynamical Systems*, vol. 3, Elsevier, 2010, pp. 379–524. Numbering follows the authors’ version of June 17, 2010: §1, (1.1), p. 4; §2.1, Hypothesis 2.1 and the one-sided characterizations after (2.2) and (2.3), p. 6, specialized to the plane at parameter zero.
- For the local graphs at the equilibrium: Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=270), Graduate Studies in Mathematics 140, American Mathematical Society, 2012, §9.2, Theorems 9.4 and 9.5, p. 259 in the author’s preliminary version.
