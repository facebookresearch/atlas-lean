# Ron–Shen duality principle

A Gabor system $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$ if and only if the adjoint Gabor system $\mathcal{G}(g, \Lambda^\circ)$ is a Riesz sequence in $L^2(\mathbb{R}^d)$, with frame and Riesz bounds scaled exactly by the lattice covolume $|\Lambda|$.

Let $d \ge 1$, let $g \in L^2(\mathbb{R}^d)$, and let $\Lambda \subset \mathbb{R}^{2d}$ be a full-rank lattice with covolume $|\Lambda| > 0$ and adjoint lattice $\Lambda^\circ$. Then for any real constants $0 < A \le B < \infty$, the following statements are equivalent:

1. $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$ with frame bounds $A$ and $B$:

$$
A\,\|f\|_{L^2(\mathbb{R}^d)}^2 \le \sum_{\lambda \in \Lambda} |\langle f, \pi(\lambda) g \rangle|^2 \le B\,\|f\|_{L^2(\mathbb{R}^d)}^2 \qquad \forall f \in L^2(\mathbb{R}^d).
$$

2. $\mathcal{G}(g, \Lambda^\circ)$ is a Riesz sequence in $L^2(\mathbb{R}^d)$ with Riesz bounds $|\Lambda| A$ and $|\Lambda| B$:

$$
|\Lambda| A\,\|c\|_{\ell^2(\Lambda^\circ)}^2 \le \left\| \sum_{\lambda^\circ \in \Lambda^\circ} c_{\lambda^\circ}\,\pi(\lambda^\circ) g \right\|_{L^2(\mathbb{R}^d)}^2 \le |\Lambda| B\,\|c\|_{\ell^2(\Lambda^\circ)}^2
$$

for every finitely supported sequence $c = (c_{\lambda^\circ})_{\lambda^\circ \in \Lambda^\circ}$. In particular, $\mathcal{G}(g, \Lambda)$ is a tight frame with frame bound $A$ if and only if $\mathcal{G}(g, \Lambda^\circ)$ is an orthogonal sequence with $\|g\|_{L^2}^2 = |\Lambda| A$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)

## Proof depends on

- [Wexler–Raz biorthogonality relations](wexler-raz-biorthogonality-relations.md)
- [Adjoint lattice and Janssen representation](adjoint-lattice-and-janssen-representation.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)

## Sources

- A. Ron and Z. Shen, *Weyl–Heisenberg frames and Riesz bases in $L_2(\mathbb{R}^d)$*, Duke Math. J. 89 (1997), 237–282, Theorem 1.3, [doi:10.1215/S0012-7094-97-08913-4](https://doi.org/10.1215/S0012-7094-97-08913-4).
- A. J. E. M. Janssen, *Duality and biorthogonality for Weyl–Heisenberg frames*, J. Fourier Anal. Appl. 1 (1995), 403–436, [doi:10.1007/s00041-001-4017-4](https://doi.org/10.1007/s00041-001-4017-4).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.4, Theorem 7.4.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
- For arbitrary full-rank lattices: M. S. Jakobsen and J. Lemvig, *Density and duality theorems for regular Gabor frames*, §3 (definition of a basic Riesz family), Theorem 6.5 and Corollary 6.6, [author postprint](https://backend.orbit.dtu.dk/ws/files/200450536/existGabor_postprint.pdf); in arXiv:1504.05347 these are on pp. 20–21, and the proof of Theorem 6.5 shows that $\{\pi(\mu)\,d(\Delta)^{-1/2} g\}_{\mu \in \Delta^\circ}$ is a basic Riesz family with bounds $A$ and $B$ for the counting measure on $\Delta^\circ$, where $d(\Delta) = |\det P|$ for $\Delta = P\mathbb{Z}^{2d}$ (§1).
