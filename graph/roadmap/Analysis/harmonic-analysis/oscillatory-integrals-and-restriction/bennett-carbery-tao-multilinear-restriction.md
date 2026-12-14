# Bennett–Carbery–Tao multilinear Fourier restriction theorem

For any $d$ compact smooth $\nu$-transversal hypersurfaces in $\mathbb{R}^d$ ($d \ge 2$), the $d$-linear Fourier extension operator maps $L^2$ to $L^{2d/(d-1)}(B_R)$ with at most $R^\varepsilon$ loss for every $\varepsilon > 0$.

Let $d \ge 2$ and $\nu > 0$, and let $(S_1, \dots, S_d)$ be a $\nu$-transversal $d$-tuple of compact smooth hypersurface patches in $\mathbb{R}^d$ with smooth surface measures $\sigma_1, \dots, \sigma_d$.

Then for every $\varepsilon > 0$ there exists a constant $C = C(d, \nu, S_1, \dots, S_d, \varepsilon) > 0$ such that for every radius $R \ge 1$, every Euclidean ball $B_R \subset \mathbb{R}^d$ of radius $R$, and all functions $g_j \in L^2(S_j, \sigma_j)$ ($1 \le j \le d$),

$$\left\| \prod_{j=1}^d |E_{S_j} g_j|^{1/d} \right\|_{L^{2d/(d-1)}(B_R)} \le C R^\varepsilon \prod_{j=1}^d \|g_j\|_{L^2(S_j, \sigma_j)}^{1/d}.$$

Equivalently, in unweighted product form,

$$\left\| \prod_{j=1}^d E_{S_j} g_j \right\|_{L^{2/(d-1)}(B_R)} \le C^d R^{d\varepsilon} \prod_{j=1}^d \|g_j\|_{L^2(S_j, \sigma_j)}.$$

Unlike linear restriction, the theorem requires no curvature assumption beyond smoothness and $\nu$-transversality of the tangent hyperplanes.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)

## Proof depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)
- [Multilinear restriction estimates with scale loss](multilinear-restriction-scale-loss.md)
- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)
- [Near-optimal multilinear Kakeya inequality](bennett-carbery-tao-multilinear-kakeya.md)
- [Multilinear restriction scale bootstrapping](multilinear-restriction-scale-bootstrap.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)
- The source's Section 2 passage from the endpoint $L^2$ restriction estimates to Theorem 1.16.

## Expansion

Break this frontier theorem into three main sub-results following Bennett–Carbery–Tao (2006): (1) the multilinear Kakeya inequality for $\nu$-transversal families of $\delta$-tubes (proved via heat-flow monotonicity of Loomis–Whitney functionals or Guth's polynomial-method proof), (2) wave-packet decomposition of $E_{S_j} g_j$ on $B_R$ into $R^{1/2} \times \dots \times R^{1/2} \times R$ tubes with $L^2$ orthogonality, and (3) induction on scales from $B_{R^{1/2}}$ to $B_R$ converting multilinear Kakeya into multilinear restriction with $R^\varepsilon$ loss.
Complete the exact spanning, smoothness and parameter-domain conventions referred to in Section 1. Resolve the open proof dependencies of multilinear Kakeya, the uncertainty lemma and Proposition 2.1. State the initial restriction estimate, the iteration on scales giving every positive loss, and the passage to the stated $p,q$ range.

A separate wave-packet result must specify the $R^{1/2}\times\cdots\times R^{1/2}\times R$ tube geometry and the exact $L^2$ orthogonality estimate used in the induction. The Section 2 uncertainty lemma and Proposition 2.1 do not themselves state that decomposition. State its hypotheses, conclusion and settled proof dependencies before using it as a result page.

## Sources

- J. Bennett, A. Carbery, and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. 196(2) (2006), 261–302, Theorem 1.15, [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
