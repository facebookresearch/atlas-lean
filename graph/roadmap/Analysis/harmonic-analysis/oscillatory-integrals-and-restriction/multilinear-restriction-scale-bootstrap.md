# Multilinear restriction scale bootstrapping

Fix $d\geq2$ and the [transversal multilinear restriction setup](transversal-multilinear-restriction-setup.md). Use the definitions of [restriction scale-loss estimates](multilinear-restriction-scale-loss.md) $R^*$ and [Kakeya scale-loss estimates](multilinear-kakeya-scale-loss.md) $K^*$.

For every $\alpha,\varepsilon\geq0$ and $2d/(d-1)\leq q\leq\infty$, the conjunction of

$$
R^*(2\times\cdots\times2\to q;\alpha)
\quad\text{and}\quad
K^*(1\times\cdots\times1\to q/2;\varepsilon)
$$

implies

$$
R^*(2\times\cdots\times2\to q;\alpha/2+\varepsilon/4).
$$

The implication covers $\alpha=0$, $\varepsilon=0$, and $q=\infty$.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)
- [Multilinear restriction estimates with scale loss](multilinear-restriction-scale-loss.md)
- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)

## Proof depends on

- The source's Section 2 uncertainty lemma, which reformulates $R^*(2\times\cdots\times2\to q;\alpha)$ through Fourier transforms of functions supported near $\Sigma_j(U_j)$; see Expansion.
- The source's Section 2 density argument giving the finite-measure convolution version of $K^*$.
- The source's Section 2 proof of Proposition 2.1.

## Expansion

State the Section 2 uncertainty lemma on its own page once its Fourier-transform normalization and the radius of the $O(R^{-1})$ support neighbourhood are fixed from a source. State the finite-measure convolution estimate and the density equivalence used in Section 2. State the localization and orthogonality steps in the proof of Proposition 2.1. The source introduces its mechanism as a multilinear version of Bourgain's bootstrapping argument and cites a bilinear treatment; any proof step delegated to those references requires its own settled result page. The separate Rademacher-function implication discussed in Section 2 is not this proposition and is not asserted here.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Proposition 2.1; Section 2, finite-measure convolution estimate and paragraph introducing the bootstrapping mechanism. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
