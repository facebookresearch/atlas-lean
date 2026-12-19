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

- [Thickened-surface formulation of multilinear restriction](thickened-surface-multilinear-restriction.md)
- [Finite-measure formulation of multilinear Kakeya](finite-measure-multilinear-kakeya.md)
- [Small-ball averaging of multilinear restriction](small-ball-averaging-multilinear-restriction.md)
- [Local Fourier energy bound for a single restriction cap](restriction-cap-local-fourier-energy.md)

## Expansion

The [thickened-surface equivalence](thickened-surface-multilinear-restriction.md) and the [finite-measure Kakeya equivalence](finite-measure-multilinear-kakeya.md) state the two reformulations used in the proof. The [small-ball averaging estimate](small-ball-averaging-multilinear-restriction.md) and the [single-cap energy bound](restriction-cap-local-fourier-energy.md) isolate the analytic steps at radius $R^{1/2}$. It remains to prove the two equivalences, justify the passage from averaged smoothing to a sum of cap energies, and apply the finite-measure Kakeya estimate at width $R^{-1/2}$ after rescaling to obtain the loss $\alpha/2+\varepsilon/4$.

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Proposition 2.1; Section 2, finite-measure convolution estimate and paragraph introducing the bootstrapping mechanism. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
