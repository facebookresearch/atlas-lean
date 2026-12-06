# Transversal hypersurfaces and the multilinear extension operator

A $d$-tuple of compact smooth hypersurface patches in $\mathbb{R}^d$ is $\nu$-transversal if the determinant of their unit normals is bounded below by $\nu$; this geometric condition governs the $d$-linear Fourier extension operator.

Let $d \ge 2$ and $\nu > 0$. Let $S_1, \dots, S_d \subset \mathbb{R}^d$ be compact smooth $(d-1)$-dimensional hypersurface patches equipped with smooth unit normal vector fields $n_j : S_j \to \mathbb{S}^{d-1}$ and smooth surface measures $d\sigma_j = \beta_j\,d\mathcal{H}^{d-1}|_{S_j}$ ($\beta_j \in C_c^\infty(S_j; [0, \infty))$).

The family $(S_1, \dots, S_d)$ is called $\nu$-transversal if for every choice of points $(\xi_1, \dots, \xi_d) \in S_1 \times \dots \times S_d$,

$$|\det(n_1(\xi_1), n_2(\xi_2), \dots, n_d(\xi_d))| \ge \nu.$$

Given $g_j \in L^2(S_j, \sigma_j)$ for $1 \le j \le d$, the associated $d$-linear Fourier extension operator produces the geometric mean

$$x \longmapsto \prod_{j=1}^d |E_{S_j} g_j(x)|^{1/d}, \qquad x \in \mathbb{R}^d.$$

Transversality eliminates the lower-dimensional concentrating Knapp examples that obstruct linear restriction, making the critical exponent $2d/(d-1)$ achievable with only subpolynomial loss.

## Depends on

- [Fourier extension operator for a smooth hypersurface](fourier-extension-operator-hypersurface.md)

## Proof depends on

None.

## Sources

- J. Bennett, A. Carbery, and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. 196(2) (2006), 261–302, §1, [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
