# Ball polyconvexity and coercivity of three-dimensional stored-energy functions

Ball's polyconvexity condition defines a class of three-dimensional hyperelastic stored-energy functions compatible with frame indifference by expressing $W(\mathbf{F})$ as a convex function of the triple $(\mathbf{F}, \operatorname{cof}\mathbf{F}, \det\mathbf{F})$, paired with $(p, q, r)$-coercivity growth bounds.

**Definition (Ball).** Let $\mathbb{M}^3_+ = \{\mathbf{F} \in \mathbb{R}^{3\times 3} : \det\mathbf{F} > 0\}$ denote orientation-preserving deformation gradients, and let $\operatorname{cof}\mathbf{F} = (\det\mathbf{F}) \mathbf{F}^{-\mathsf{T}}$ denote the cofactor matrix of $\mathbf{F}$.

**1. (Polyconvexity.)** A stored-energy function $W \colon \mathbb{M}^3_+ \to \mathbb{R}$ is **polyconvex** when there exists a convex function $\Phi \colon \mathbb{R}^{3\times 3} \times \mathbb{R}^{3\times 3} \times (0, \infty) \to \mathbb{R}$ such that

$$
W(\mathbf{F}) = \Phi\bigl(\mathbf{F}, \operatorname{cof}\mathbf{F}, \det\mathbf{F}\bigr) \qquad \text{for all } \mathbf{F} \in \mathbb{M}^3_+.
$$

**2. (Growth and coercivity.)** $W$ satisfies **Ball $(p, q, r)$-coercivity** for exponents $p \ge 2$, $q \ge \frac{p}{p-1}$, $r > 1$ when there exist constants $\alpha > 0$ and $\beta \in \mathbb{R}$ such that

$$
W(\mathbf{F}) \ge \alpha\bigl(|\mathbf{F}|^p + |\operatorname{cof}\mathbf{F}|^q + (\det\mathbf{F})^r\bigr) + \beta \qquad \text{for all } \mathbf{F} \in \mathbb{M}^3_+,
$$

together with the physical blow-up condition $W(\mathbf{F}) \to +\infty$ as $\det\mathbf{F} \downarrow 0$ (for compressible solids; for incompressible solids, $\det\mathbf{F} = 1$ is enforced as a pointwise constraint and the $(\det\mathbf{F})^r$ term is omitted).

## Depends on

- [Hyperelastic material](../../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)
- [Rank-one convex functions on 2×2 matrices](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/rank-one-convexity-and-quasiconvexity/is-rank-one-convex.md)
- [Morrey quasiconvex functions on 2×2 matrices](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/rank-one-convexity-and-quasiconvexity/is-morrey-quasiconvex.md)

## Proof depends on

None.

## Sources

- J. M. Ball, "Convexity conditions and existence theorems in nonlinear elasticity", *Archive for Rational Mechanics and Analysis* 63 (1977), 337–403, Section 4, Definition 4.1, [doi:10.1007/BF00279992](https://doi.org/10.1007/BF00279992).
- P. G. Ciarlet, *Mathematical Elasticity, Volume I: Three-Dimensional Elasticity* (North-Holland, 1988), Chapter 4, Section 4.9, [ISBN 978-0-444-70259-3](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/20/suppl/C).
