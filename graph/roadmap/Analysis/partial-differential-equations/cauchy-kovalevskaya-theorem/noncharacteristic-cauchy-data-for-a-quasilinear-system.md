# Noncharacteristic Cauchy data for a quasilinear system

Consider an order-$k$ system for $u:\mathbb R^n\to\mathbb R^m$, with $k\ge1$, of the form

$$
\sum_{|\alpha|=k} A_\alpha(x,J^{k-1}u)\,\partial^\alpha u(x)
       +c(x,J^{k-1}u)=0.
$$

For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers, $|\alpha|=\sum_i\alpha_i$ and $\partial^\alpha u$ is the corresponding mixed partial derivative. The $A_\alpha$ are real $m\times m$ matrices and $c$ is a vector in $\mathbb R^m$ at each argument. Fix transverse Cauchy data on a smooth hypersurface $\Sigma$. At $x\in\Sigma$, write $J$ for the full jet through order $k-1$ specified there by these data and their tangential derivatives. In smooth coordinates $y$ with $\Sigma$ given by $y_n=0$, its tangent space at $x$ is the kernel of $Dy_n(x)$. The data are **noncharacteristic at $x$** if for every nonzero covector $\xi$ vanishing on this tangent space the matrix

$$
\sum_{|\alpha|=k} A_\alpha(x,J)\,\xi^\alpha,
\qquad \xi^\alpha=\prod_{i=1}^{n}\xi_i^{\alpha_i},
$$

is invertible, where $\xi_i=\xi(e_i)$ in the standard coordinate basis $(e_i)$ of $\mathbb R^n$.

## Depends on

- [Transverse Cauchy data on a hypersurface](transverse-cauchy-data-on-a-hypersurface.md)
- [Model space $\mathbb{R}^d$ of the Cauchy–Kovalevskaya problem](e.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)
- [Multi Indices](../../../Biology/systems-biology/stochastic-reaction-networks/mathematical-programming-bounds-for-the-cme/multi-indices.md)
- [Multi-index monomial](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Recovery of the boundary jet from transverse Cauchy data](recovery-of-the-boundary-jet-from-transverse-data.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §39.1, equations (39.11)–(39.12), printed p. 838; Definition 39.6, p. 839, and the equivalent conormal test immediately following it, p. 840.
