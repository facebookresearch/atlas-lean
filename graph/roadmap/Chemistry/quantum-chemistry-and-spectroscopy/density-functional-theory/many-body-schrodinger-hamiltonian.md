# Many-body Schrödinger Hamiltonian

Let $d,N\ge1$ be integers. Write $X=(x_1,\dots,x_N)\in\mathbb R^{dN}$, where $x_i\in\mathbb R^d$ is the position of particle $i$. Let $v,w$ be real potentials on $\mathbb R^d$, with $w$ even: $w(-x)=w(x)$.

The total potential is

$$
V(X)=\sum_{i=1}^{N}v(x_i)+\sum_{1\le i<j\le N}w(x_i-x_j).
$$

The associated formal $N$-body Schrödinger expression on [$L^2(\mathbb R^{dN})$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) is

$$
H^N(v)=-\sum_{i=1}^{N}\Delta_{x_i}+V(X),
$$

where $\Delta_{x_i}$ is the [Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md) in the coordinate $x_i$. For $N=1$, the pair-interaction sum is empty and equals zero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

None.

## Sources

- Louis Garrigue, *Unique continuation for many-body Schrödinger operators and the Hohenberg-Kohn theorem*, Math. Phys. Anal. Geom. 21 (2018), article 27, §1.2 (Hamiltonian) and §3 (displayed definition of the total potential). Author's revised version: [arXiv:1804.07564v7](https://arxiv.org/abs/1804.07564v7), the same section locators.
