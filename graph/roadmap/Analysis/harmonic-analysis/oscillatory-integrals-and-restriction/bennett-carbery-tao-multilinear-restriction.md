# Bennett–Carbery–Tao multilinear Fourier restriction theorem

For any $d$ compact smooth $\nu$-transversal hypersurfaces in $\mathbb{R}^d$ ($d \ge 2$), the $d$-linear Fourier extension operator maps $L^2$ to $L^{2d/(d-1)}(B_R)$ with at most $R^\varepsilon$ loss for every $\varepsilon > 0$.

Let $d \ge 2$ and $\nu > 0$, and let $(S_1, \dots, S_d)$ be a $\nu$-transversal $d$-tuple of compact smooth hypersurface patches in $\mathbb{R}^d$ with smooth surface measures $\sigma_1, \dots, \sigma_d$.

Then for every $\varepsilon > 0$ there exists a constant $C = C(d, \nu, S_1, \dots, S_d, \varepsilon) > 0$ such that for every radius $R \ge 1$, every Euclidean ball $B_R \subset \mathbb{R}^d$ of radius $R$, and all functions $g_j \in L^2(S_j, \sigma_j)$ ($1 \le j \le d$),

$$\left\| \prod_{j=1}^d |E_{S_j} g_j|^{1/d} \right\|_{L^{2d/(d-1)}(B_R)} \le C R^\varepsilon \prod_{j=1}^d \|g_j\|_{L^2(S_j, \sigma_j)}^{1/d}.$$

Equivalently, in unweighted product form,

$$\left\| \prod_{j=1}^d E_{S_j} g_j \right\|_{L^{2/(d-1)}(B_R)} \le C^d R^{d\varepsilon} \prod_{j=1}^d \|g_j\|_{L^2(S_j, \sigma_j)}.$$

Unlike linear restriction, the theorem requires no curvature assumption beyond smoothness and $\nu$-transversality of the tangent hyperplanes.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The extended $L^p$ seminorm of a function](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)
- [The character-weighted Fourier integral](../fourier-transform/fourier-integral-for-a-bilinear-pairing/the-character-weighted-fourier-integral.md)
- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)

## Proof depends on

- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [Comparison of $L^p$ seminorms for $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)
- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Multilinear restriction estimates with scale loss](multilinear-restriction-scale-loss.md)
- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)
- [Near-optimal multilinear Kakeya inequality](bennett-carbery-tao-multilinear-kakeya.md)
- [Multilinear restriction scale bootstrapping](multilinear-restriction-scale-bootstrap.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

- An initial bound for the $L^{2/(d-1)}(B_R)$ norm of the product of the extensions with a fixed power loss in $R$.
- A decomposition of each $E_{S_j}g_j$ on $B_R$ into wave packets localized to tubes of length $R$ and width $R^{1/2}$, with an $L^2$ orthogonality estimate.
- The implication from the parametrized restriction estimate on $B(0,R)$ to the estimate for the smooth surface measures $\sigma_j$ on balls of radius $R$ with arbitrary centres.

## Sources

- J. Bennett, A. Carbery, and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. 196(2) (2006), 261–302, Theorem 1.15, [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
