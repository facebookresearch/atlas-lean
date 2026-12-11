# Mixed coordinates for transverse divisors

Let $p\in(\mathbb C^*)^d$ and let $Q_1,\dots,Q_k$ be holomorphic near $p$, all vanishing there, with jointly independent differentials at $p$, where $1\le k\le d$. Choose an ordered list $\pi$ of $d-k$ complementary coordinate indices so that the $Q$-Jacobian minor in the other $k$ coordinates is invertible. Then

$$\Psi(z)=(Q_1(z),\dots,Q_k(z),(z_j-p_j)_{j\in\pi})$$

is a local holomorphic coordinate chart with holomorphic inverse. It sends the common zero set $S$ to the locus where the first $k$ chart coordinates vanish. For $z\in S$ in this chart, the augmented lognormal matrix is $\Gamma_\Psi(z)=J_\Psi(z)\operatorname{diag}(z_1,\dots,z_d)$. Its first $k$ rows are $(z_l\,\partial_l Q_j(z))_{l=1}^d$, and its remaining rows, in the order $\pi$, are $z_j e_j^\top$, where $e_j$ are the coordinate basis vectors.

A normal integration torus is the inverse image of a product of sufficiently small circles centred at zero in the first $k$ chart coordinates, at fixed remaining coordinates. Use increasing angles in the order $Q_1,\dots,Q_k$; with a tangential chain use the normal coordinates first in the product orientation.

## Depends on

- [Multiple points of a pole hypersurface](multiple-points-of-a-pole-hypersurface.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.2, (10.3)–(10.4) and following paragraph, printed pp. 315–316; Appendix C, (C.2.6), Definition C.16 and the orientation remark following Theorem C.17, printed pp. 510–513. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=316).
