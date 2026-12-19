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

## Expansion

- Prove that $R^*(2\times\cdots\times2\to q;\alpha)$ holds if and only if $\|\prod_{j=1}^d\widehat{f_j}\|_{L^{q/d}(B(0,R))}\le CR^{\alpha-d/2}\prod_{j=1}^d\|f_j\|_2$ for all $R\ge1$ and all $f_j$ supported in $\Sigma_j(U_j)+O(R^{-1})$ (Bennett–Carbery–Tao, Section 2, the uncertainty lemma, stated with a reference to Tao, Vargas and Vega, Proposition 4.3).
- Prove that $K^*(1\times\cdots\times1\to q;\varepsilon)$ is equivalent to the same estimate for finite measures convolved with the characteristic functions of tubes (Bennett–Carbery–Tao, Section 2, stated without proof as following from density arguments).

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Proposition 2.1; Section 2, finite-measure convolution estimate and paragraph introducing the bootstrapping mechanism. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
