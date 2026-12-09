# Necessary density condition for regular Gabor frames

A regular Gabor system $\mathcal{G}(g, \Lambda)$ can form a frame for $L^2(\mathbb{R}^d)$ only when the lattice covolume satisfies $|\Lambda| \le 1$ (critical or oversampled density), and it is a Riesz basis if and only if it is a frame at critical density $|\Lambda| = 1$.

Let $d \ge 1$, let $g \in L^2(\mathbb{R}^d)$, and let $\Lambda \subset \mathbb{R}^{2d}$ be a full-rank lattice of covolume $|\Lambda| > 0$ (for a rectangular lattice $\Lambda = \alpha \mathbb{Z}^d \times \beta \mathbb{Z}^d$ with $\alpha, \beta > 0$, $|\Lambda| = (\alpha \beta)^d$).

1. **Frame density barrier.** If $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$, then $|\Lambda| \le 1$.
2. **Critical density for Riesz bases.** $\mathcal{G}(g, \Lambda)$ is a Riesz basis for $L^2(\mathbb{R}^d)$ if and only if $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R}^d)$ and $|\Lambda| = 1$.
3. **Incompleteness at undersampling.** If $|\Lambda| > 1$, then $\mathcal{G}(g, \Lambda)$ is incomplete in $L^2(\mathbb{R}^d)$ (its closed linear span is a proper subspace of $L^2(\mathbb{R}^d)$).

For frames, the density bound follows directly from Wexler–Raz and Ron–Shen duality: if $\mathcal{G}(g, \Lambda)$ is a frame with canonical dual $\tilde{g} = S_{g,\Lambda}^{-1} g$, then $\langle \tilde{g}, g \rangle = |\Lambda|$, while by minimal-norm optimality of canonical frame coefficients for $g$, $|\Lambda| = \langle g, \tilde{g} \rangle = \|C_{\tilde{g}} g\|_{\ell^2}^2 \le 1$ (since $e_0 = \delta_{\cdot, 0}$ represents $g$ with $\ell^2$-norm $1$), with equality if and only if $\mathcal{G}(g, \Lambda)$ is exact.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Wexler–Raz biorthogonality relations](wexler-raz-biorthogonality-relations.md)
- [Ron–Shen duality principle](ron-shen-duality-principle.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)

## Proof depends on

- [Wexler–Raz biorthogonality relations](wexler-raz-biorthogonality-relations.md)
- [Ron–Shen duality principle](ron-shen-duality-principle.md)
- [Frame operator, canonical dual, and minimal-norm reconstruction](hilbert-frame-operator-and-canonical-dual.md)
- [Equivalence of Riesz bases and exact frames](riesz-basis-exact-frame-equivalence.md)

## Sources

- J. Ramanathan and T. Steger, *Incompleteness of sparse coherent states*, Appl. Comput. Harmon. Anal. 2 (1995), 148–153, [doi:10.1006/acha.1995.1010](https://doi.org/10.1006/acha.1995.1010).
- I. Daubechies, H. J. Landau, and Z. Landau, *Gabor time-frequency lattices and the Wexler–Raz identity*, J. Fourier Anal. Appl. 1 (1995), 437–478, [doi:10.1007/s00041-001-4018-3](https://doi.org/10.1007/s00041-001-4018-3).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.5, Theorem 7.5.1 and Corollary 7.5.2, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
