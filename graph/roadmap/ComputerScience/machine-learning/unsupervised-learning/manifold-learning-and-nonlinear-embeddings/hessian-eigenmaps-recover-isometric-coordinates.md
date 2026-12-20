# Hessian eigenmaps recover isometric coordinates

For a manifold locally isometric to a connected open subset of $\mathbb R^d$, the null space of the tangent-Hessian quadratic form is spanned by constants and the isometric coordinates, so it determines the parametrization up to an affine change of basis.

**Theorem (Donoho–Grimes).** Let $M\subset\mathbb R^D$ be a $d$-dimensional smooth Riemannian submanifold that is the image of a connected open set $\Theta\subseteq\mathbb R^d$ under a smooth map $\psi:\Theta\to M$ that is a local isometry and a homeomorphism onto $M$ (no convexity of $\Theta$ is required). For $f\in C^2(M)$ let $H_f^{\tan}(m)$ be the Hessian of $f$ at $m$ computed in orthonormal coordinates of the tangent space $T_mM$, and define

$$
\mathcal H(f)=\int_M\big\|H_f^{\tan}(m)\big\|_F^2\,dm.
$$

Then the null space $\{f\in C^2(M):\mathcal H(f)=0\}$ is the $(d+1)$-dimensional space spanned by the constant function and the coordinate functions $m\mapsto\theta_k(\psi^{-1}(m))$, $k=1,\dots,d$. Consequently any basis of the null space orthogonal to constants recovers the isometric coordinates up to an invertible affine transformation; fixing the metric normalization (for instance orthonormality with respect to a known volume measure, as in the source's algorithm) is an additional step, and no claim is made here about finite discretizations.

## Expansion

Show that the tangent Hessian of $f$ at $m$ equals the Euclidean Hessian of $f\circ\psi$ at $\psi^{-1}(m)$, because $\psi$ is a local isometry and in such coordinates the Hessian on a Euclidean domain is the second derivative (the existing Euclidean Hessian identity). Deduce $\mathcal H(f)=\int_\Theta\|\nabla^2(f\circ\psi)\|_F^2\,d\theta$, and use connectedness of $\Theta$ to conclude that a $C^2$ function with vanishing Hessian is affine, giving the null space. An affine function space has no canonical scale, which is why recovery is up to affine transformations.

## Depends on

- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)

## Proof depends on

- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: locally linear embedding techniques for high-dimensional data*, Proceedings of the National Academy of Sciences 100(10) (2003), main theorem on the null space of $\mathcal H$. <https://doi.org/10.1073/pnas.1031596100>
