# Diagonal-ray remedy restores full column rank

Adding a single diagonal ray measurement $a + d$ to the two-by-two orthogonal projection system eliminates the checkerboard ghost, yielding a $5 \times 4$ operator of full column rank $4$ with trivial null space and explicit left-inverse recovery.

**Theorem.** Augment the [two-by-two orthogonal projection operator](two-by-two-orthogonal-projection-operator.md) $A$ by the main-diagonal ray $d_1 = a + d$ to form the $5 \times 4$ linear operator

$$\tilde{A} = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \\ 1 & 0 & 0 & 1 \end{pmatrix} : \mathbb{R}^4 \to \mathbb{R}^5.$$

**1. (Full column rank and trivial kernel.)** For the checkerboard vector $g = (1, -1, -1, 1)^\mathsf{T}$, $\tilde{A} g = (0, 0, 0, 0, 2)^\mathsf{T} \ne 0$, so $\operatorname{rank}(\tilde{A}) = 4$ and $\ker(\tilde{A}) = \{0\}$.

**2. (Moore–Penrose left inverse.)** The matrix $\tilde{A}$ has the Moore–Penrose left inverse $\tilde{A}^+$ (given by $(\tilde{A}^\mathsf{T} \tilde{A})^{-1} \tilde{A}^\mathsf{T}$), satisfying $\tilde{A}^+ \tilde{A} = I_4$:

$$\tilde{A}^+ = \frac{1}{4} \begin{pmatrix} 1 & -1 & 1 & -1 & 2 \\ 2 & 0 & 0 & 2 & -2 \\ 0 & 2 & 2 & 0 & -2 \\ -1 & 1 & -1 & 1 & 2 \end{pmatrix}.$$

**3. (Closed-form recovery.)** For every noiseless measurement $y = (r_1, r_2, s_1, s_2, d_1)^\mathsf{T} = \tilde{A} x$ (which necessarily satisfies the compatibility law $r_1 + r_2 = s_1 + s_2$), the unique pixel attenuation vector is recovered as

$$a = \frac{r_1 - s_2 + d_1}{2}, \quad b = \frac{r_1 + s_2 - d_1}{2}, \quad c = \frac{r_2 + s_1 - d_1}{2}, \quad d = \frac{s_2 - r_1 + d_1}{2}.$$

**4. (Poisson photon-law identifiability.)** For any positive incident photon intensities $I_0 \in \mathbb{R}_{>0}^5$, the induced [photon observation law](../photon-observation-law/photon-law.md) is injective on $\mathbb{R}^4$.

**Proof sketch.** Since $\ker(A) = \operatorname{span}\{g\}$ and $(1, 0, 0, 1) g = 2 \ne 0$, any $v \in \ker(\tilde{A}) \subset \ker(A)$ must vanish, giving $\ker(\tilde{A}) = \{0\}$ and $\operatorname{rank}(\tilde{A}) = 4$. Direct matrix multiplication verifies $\tilde{A}^+ \tilde{A} = I_4$ and symmetry of $\tilde{A} \tilde{A}^+$, confirming $\tilde{A}^+$ is the Moore–Penrose pseudoinverse. On consistent data $r_1 + r_2 = s_1 + s_2$, substituting $s_1 - r_2 = r_1 - s_2$ simplifies $\tilde{A}^+ y$ to the displayed four closed-form formulas. Injectivity of the photon law follows from [photon identifiability characterization](../photon-observation-law/photon-identify-iff.md) once $\tilde{A}$ is injective and $I_0 > 0$.

## Remarks

This finite-grid remedy contrasts sharply with continuous tomography: on a fixed $2 \times 2$ pixel grid, adding one third-angle ray reduces the null space from $\operatorname{span}\{g\}$ to $\{0\}$. In the continuous setting, the [Fourier slice theorem](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon-can-be-diagonalized-and-pseudo-inv.md) establishes uniqueness on $\mathcal{S}(\mathbb{R}^2)$ from projections over all angles $\theta \in [0, \pi)$ (and any infinite set of angles suffices for compactly supported functions, since $\hat{f}$ is real-analytic), whereas any finite set of continuous projection angles retains an infinite-dimensional smooth null space ([continuous finite-angle ghosts](finite-angle-continuous-nullspace-ghosts.md)).

## Depends on

- [Two-by-two orthogonal projection operator](two-by-two-orthogonal-projection-operator.md)
- [Checkerboard null space of orthogonal two-by-two projections](checkerboard-nullspace-of-orthogonal-projections.md)
- [Photon observation law](../photon-observation-law/photon-law.md)

## Proof depends on

- [Checkerboard null space of orthogonal two-by-two projections](checkerboard-nullspace-of-orthogonal-projections.md)
- [Photon identifiability characterization](../photon-observation-law/photon-identify-iff.md)

## Sources

- G. T. Herman and A. Kuba (eds.), *Discrete Tomography: Foundations, Algorithms, and Applications*, Birkhäuser (1999), Chapter 1 (switching components on $2 \times 2$ grids; the $5 \times 4$ diagonal-ray left inverse and full-rank verification here is a self-contained linear-algebra worked calculation), <https://doi.org/10.1007/978-1-4612-1568-4>.
- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter II (contrast between continuous uniqueness and finite-angle indeterminacy), <https://doi.org/10.1137/1.9780898719284>.
