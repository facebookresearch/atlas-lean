# Hyperbolic geodesic flow as a homogeneous flow on $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$

For a compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of constant curvature $K = -1$ and genus $g \ge 2$, the unit tangent bundle $SM$ identifies smoothly with $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$, with the geodesic and stable/unstable horocycle generators given by the standard $\mathfrak{sl}_2(\mathbb{R})$ triple $(X, U_+, U_-)$.

Let $\Gamma \subset \mathrm{PSL}(2, \mathbb{R})$ be a torsion-free cocompact Fuchsian group acting isometrically on the upper half-plane $\mathbb{H}^2 = \{x + i y : y > 0\}$ with hyperbolic metric $g = y^{-2}(dx^2 + dy^2)$ of constant Gaussian curvature $K = -1$, so that $M = \Gamma \backslash \mathbb{H}^2$ is a compact oriented hyperbolic surface of genus $g \ge 2$ and area $\operatorname{Area}(M) = 4\pi(g - 1) = 2\pi |\chi(M)|$. The transitive, free isometric action of $\mathrm{PSL}(2, \mathbb{R})$ on $S\mathbb{H}^2$ induces a diffeomorphism $SM \cong \Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$. Consider the left-invariant vector fields on $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$ corresponding to the $\mathfrak{sl}_2(\mathbb{R})$ basis

$$
X = \frac{1}{2} \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \qquad U_+ = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad U_- = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix},
$$

which satisfy $[X, U_+] = U_+$, $[X, U_-] = -U_-$, and $[U_+, U_-] = 2X$. Right translation by $e^{tX} = \operatorname{diag}(e^{t/2}, e^{-t/2})$ is the unit-speed geodesic flow $\varphi_t$ on $SM$; since $\operatorname{Ad}(e^{-tX}) U_+ = e^{-t} U_+$ and $\operatorname{Ad}(e^{-tX}) U_- = e^{t} U_-$, the stable and unstable bundles are framed by $E_s = \mathbb{R} U_+$ and $E_u = \mathbb{R} U_-$. The Casimir element

$$
\Omega := X^2 + \frac{1}{2}(U_+ U_- + U_- U_+) = X^2 - X + U_+ U_- = X^2 + X + U_- U_+
$$

acts on right-$\mathrm{PSO}(2)$-invariant functions (pulled back from $M = \Gamma \backslash \mathbb{H}^2$) as the hyperbolic Laplace–Beltrami operator $\Delta_g$.

## Depends on

- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Horocycle one-parameter subgroup](../../../../Dynamics/homogeneous-dynamics/unipotent-flows/horocycle.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

None.

## Sources

- S. Dyatlov, F. Faure, and C. Guillarmou, *Power spectrum of the geodesic flow on hyperbolic manifolds*, Anal. PDE 8 (2015), no. 4, 923–986, §4, [DOI: 10.2140/apde.2015.8.923](https://doi.org/10.2140/apde.2015.8.923).
- M. Einsiedler and T. Ward, *Ergodic Theory with a View towards Number Theory*, Graduate Texts in Mathematics 259, Springer, 2011, Chapter 9, [DOI: 10.1007/978-0-85729-021-2](https://doi.org/10.1007/978-0-85729-021-2).
