# Checkerboard null space of orthogonal two-by-two projections

Measuring only the two orthogonal projection views of a $2 \times 2$ pixel grid yields a rank-3 operator with a one-dimensional null space spanned by the checkerboard ghost, proving exact uniqueness fails even with zero measurement noise.

**Theorem.** Let $A : \mathbb{R}^4 \to \mathbb{R}^4$ be the [two-by-two orthogonal projection operator](two-by-two-orthogonal-projection-operator.md) on $x = (a, b, c, d)^\mathsf{T}$, and let $g = (1, -1, -1, 1)^\mathsf{T}$ correspond to the checkerboard grid

$$G = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}.$$

**1. (Rank and one-dimensional kernel.)** $\operatorname{rank}(A) = 3$, with row dependency $r_1 + r_2 - s_1 - s_2 = 0$, and $\ker(A) = \operatorname{span}\{g\}$ is one-dimensional.

**2. (Non-uniqueness on the nonnegative cone.)** Exact reconstruction fails on $\mathbb{R}_{\ge 0}^4$ even with noiseless data: the distinct nonnegative grids

$$X_1 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}, \qquad X_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$$

satisfy $X_1 - X_2 = G$ and produce identical projections $A x_1 = A x_2 = (1, 1, 1, 1)^\mathsf{T}$.

**3. (Non-identification of the Poisson photon law.)** For any positive incident photon intensities $I_0 \in \mathbb{R}_{>0}^4$, the induced independent-Poisson [photon observation law](../photon-observation-law/photon-law.md) is not injective on $\mathbb{R}_{\ge 0}^4$.

**Proof sketch.** Row reduction of $A$ yields three pivots (rows 1, 2, 3) and a fourth row equal to row 1 plus row 2 minus row 3, so $\operatorname{rank}(A) = 3$. By rank–nullity $\dim \ker(A) = 4 - 3 = 1$, and direct substitution confirms $A g = 0$, hence $\ker(A) = \operatorname{span}\{g\}$. Setting $x_1 = (1, 0, 0, 1)^\mathsf{T}$ and $x_2 = (0, 1, 1, 0)^\mathsf{T} = x_1 - g$ gives two distinct vectors in $\mathbb{R}_{\ge 0}^4$ with $A x_1 = A x_2 = (1, 1, 1, 1)^\mathsf{T}$. Applying [non-identification from a kernel direction](../photon-observation-law/photon-not-identify-of-kernel.md) with $x = x_1$ and $v = -g$ proves non-injectivity of the photon law.

## Depends on

- [Two-by-two orthogonal projection operator](two-by-two-orthogonal-projection-operator.md)
- [Photon observation law](../photon-observation-law/photon-law.md)

## Proof depends on

- [Two-by-two orthogonal projection operator](two-by-two-orthogonal-projection-operator.md)
- [Non-identification from a kernel direction](../photon-observation-law/photon-not-identify-of-kernel.md)

## Sources

- G. T. Herman and A. Kuba (eds.), *Discrete Tomography: Foundations, Algorithms, and Applications*, Birkhäuser (1999), Chapter 1 (Ryser switching component $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ and non-uniqueness from two orthogonal projections), <https://doi.org/10.1007/978-1-4612-1568-4>.
- G. T. Herman, *Fundamentals of Computerized Tomography: Image Reconstruction from Projections*, 2nd ed., Springer (2009), Chapter 11 (underdetermined discrete ray-sum systems and null-space ambiguities), <https://doi.org/10.1007/978-1-84628-723-7>.
