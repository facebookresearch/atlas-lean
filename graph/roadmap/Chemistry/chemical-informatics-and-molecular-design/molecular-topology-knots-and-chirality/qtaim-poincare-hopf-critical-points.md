# Poincare-Hopf Critical Point Relation for Molecular Electron Densities

For a smooth model electron density on three-space that decreases radially outside a ball and has only non-degenerate critical points, the numbers of nuclear, bond, ring and cage critical points satisfy $n - b + r - c = 1$.

Let $\rho \in C^2(\mathbb{R}^3)$ be real valued. Assume (i) there is $R > 0$ such that $\mathbf{x} \cdot \nabla \rho(\mathbf{x}) < 0$ for all $|\mathbf{x}| \ge R$, and (ii) every critical point $\mathbf{x}_0$ of $\rho$, meaning $\nabla \rho(\mathbf{x}_0) = 0$, is non-degenerate, meaning the Hessian $H(\mathbf{x}_0)$ is invertible. By (i) all critical points lie in the open ball of radius $R$, and by (ii) they are isolated, so there are finitely many. Classify a critical point by the number of negative eigenvalues of its Hessian: let $n$ be the number with three negative eigenvalues (local maxima, nuclear or $(3,-3)$ points), $b$ the number with two (bond or $(3,-1)$ points), $r$ the number with one (ring or $(3,+1)$ points), and $c$ the number with none (local minima, cage or $(3,+3)$ points).

**Theorem.** Under hypotheses (i) and (ii),

$$
n - b + r - c = 1 .
$$

## Context

This topological constraint is used throughout the quantum theory of atoms in molecules to check the completeness of computed sets of critical points of a charge density. All-electron densities have cusps at the nuclei rather than smooth maxima; the relation applies to smooth model or pseudo densities and to the true density once each nuclear cusp is counted as a local maximum.

## Depends on

None.

## Proof depends on

None.

## Expansion

Apply the Poincare-Hopf theorem to the vector field $\nabla \rho$ on the closed ball $B$ of radius $R$. At a non-degenerate zero the index of $\nabla \rho$ is the sign of $\det H$, which is $(-1)^k$ when $H$ has $k$ negative eigenvalues, so the sum of indices is $-n + b - r + c$. By hypothesis (i), on $\partial B$ the field $\nabla \rho$ is homotopic through non-vanishing fields to the inward normal $-\mathbf{x}$, whose index sum equals the degree of the antipodal map of $S^2$, namely $-1$. Equating gives $n - b + r - c = 1$. Prerequisites are the Poincare-Hopf theorem for fields on a ball with prescribed boundary behavior (or equivalently the degree of the Gauss map of $\nabla \rho$ on a large sphere), the local index formula at non-degenerate zeros, and the straight-line homotopy from $\nabla \rho$ to $-\mathbf{x}$, which never vanishes because $\mathbf{x} \cdot \nabla \rho < 0$ there.

## Sources

- [R. F. W. Bader, Atoms in Molecules: A Quantum Theory, Clarendon Press, Oxford (1990), Ch. 2](https://global.oup.com/academic/product/atoms-in-molecules-9780198558651)
- [K. Collard, G. G. Hall, Orthogonal trajectories of the electron density, International Journal of Quantum Chemistry 12 (1977) 623-637](https://doi.org/10.1002/qua.560120404)
