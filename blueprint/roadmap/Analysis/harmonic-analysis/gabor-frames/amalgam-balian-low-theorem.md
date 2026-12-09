# Amalgam and Feichtinger-algebra Balian–Low theorem

No window in Feichtinger's algebra $S_0(\mathbb{R}^d)$ (nor in the Wiener amalgam space $W(C_0, \ell^1)$ in dimension one) can generate a Gabor Riesz basis or orthonormal basis for $L^2(\mathbb{R}^d)$ on any full-rank lattice; every Gabor frame with $g \in S_0(\mathbb{R}^d)$ must therefore be strictly oversampled with $|\Lambda| < 1$.

Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^{2d}$ be a full-rank lattice, and let $g \in S_0(\mathbb{R}^d)$. Then:

1. $\mathcal{G}(g, \Lambda)$ cannot be a Riesz basis (and in particular cannot be an orthonormal basis) for $L^2(\mathbb{R}^d)$.
2. If $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$, then the lattice covolume satisfies the strict inequality $|\Lambda| < 1$.

In dimension $d = 1$ for rectangular lattices $a \mathbb{Z} \times b \mathbb{Z}$ ($a, b > 0$), the same conclusion holds under the weaker amalgam assumption $g \in W(C_0, \ell^1)(\mathbb{R})$ (meaning $g$ is continuous and $\sum_{k \in \mathbb{Z}} \sup_{x \in [0, 1]} |g(x - k)| < \infty$): rescaling reduces $ab = 1$ to $a = b = 1$, where $Z g$ is continuous and therefore has a zero in $[0, 1)^2$ by the Zak-transform zero theorem. The general $d$-dimensional statement for $S_0(\mathbb{R}^d)$ and arbitrary full-rank lattices $\Lambda$ extends this obstruction to all dimensions and symplectic lattice geometries.

## Depends on

- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Necessary density condition for regular Gabor frames](gabor-frame-density-theorem.md)
- [Mandatory zero of a continuous Zak transform](zak-transform-zero-theorem.md)

## Proof depends on

- [Mandatory zero of a continuous Zak transform](zak-transform-zero-theorem.md)
- [Necessary density condition for regular Gabor frames](gabor-frame-density-theorem.md)
- [Balian–Low uncertainty theorem](balian-low-theorem.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)

## Sources

- J. J. Benedetto, C. Heil, and D. F. Walnut, *Differentiation and the Balian–Low theorem*, J. Fourier Anal. Appl. 1 (1995), 355–402, §4, [doi:10.1007/s00041-001-4016-5](https://doi.org/10.1007/s00041-001-4016-5).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 8, §8.4, Theorem 8.4.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- K. Gröchenig and E. Malinnikova, *Phase space localization of Riesz bases for $L^2(\mathbb{R}^d)$*, Rev. Mat. Iberoam. 29 (2013), 115–134, Theorem 1.1, [doi:10.4171/RMI/715](https://doi.org/10.4171/RMI/715).
