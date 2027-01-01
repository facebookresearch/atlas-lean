# Orthogonal symmetries of a planar lattice and of its angular dual

Let $\Gamma\subset\mathbb R^2$ be a full-rank lattice with angular dual lattice $\Lambda=\{k:k\cdot\gamma\in2\pi\mathbb Z\text{ for all }\gamma\in\Gamma\}$, as in [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md).

1. An orthogonal linear map $R$ of $\mathbb R^2$ satisfies $R\Lambda=\Lambda$ if and only if $R\Gamma=\Gamma$.
2. Let $u,v$ be a basis of $\Lambda$ and let $u',v'$ be a basis of $\Lambda$ with the same Gram matrix: $|u'|^2=|u|^2$, $|v'|^2=|v|^2$ and $u'\cdot v'=u\cdot v$. Then the linear map $R$ with $Ru=u'$ and $Rv=v'$ is orthogonal and $R\Lambda=\Lambda$, hence $R\Gamma=\Gamma$.

## Depends on

- [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md)
- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md)
- Orthogonal linear maps of $\mathbb R^2$ and Gram matrices (plain text).

## Proof depends on

- [Existence of a dual basis for a perfect pairing](../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/exists-dual-basis.md): for the pairing $(k,x)\mapsto k\cdot x/(2\pi)$, the basis $k_1,k_2$ with $k_i\cdot g_j=2\pi\delta_{ij}$.
- Bilinearity of the inner product; for a basis $g_1,g_2$ of $\Gamma$, the vectors $k_1,k_2$ with $k_i\cdot g_j=2\pi\delta_{ij}$ form a basis of $\Lambda$, and $\Gamma=\{\gamma:k\cdot\gamma\in2\pi\mathbb Z\text{ for all }k\in\Lambda\}$; for orthogonal $R$, $Rk\cdot\gamma=k\cdot R^{-1}\gamma$ (plain text).

## Expansion

- Formalize the correspondence between orthogonal symmetries of a planar lattice and of its angular dual.

## Sources

- The result is derived here.
