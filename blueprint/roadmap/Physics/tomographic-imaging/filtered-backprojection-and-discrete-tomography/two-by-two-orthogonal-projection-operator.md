# Two-by-two orthogonal projection operator

The two-by-two orthogonal projection operator maps a four-pixel attenuation grid to its two horizontal row sums and two vertical column sums, serving as the minimal two-dimensional model of few-view discrete computed tomography.

**Definition.** Represent a $2 \times 2$ pixel attenuation grid

$$X = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathbb{R}^{2 \times 2}$$

by the flattened attenuation vector $x = (a, b, c, d)^\mathsf{T} \in \mathbb{R}^4$. Under unit pixel width and monochromatic Beer–Lambert line-integral linearization, the **orthogonal two-view projection operator** $A : \mathbb{R}^4 \to \mathbb{R}^4$ measures the two row sums $(r_1, r_2) = (a + b, c + d)$ and the two column sums $(s_1, s_2) = (a + c, b + d)$:

$$A = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \end{pmatrix}, \qquad A x = \begin{pmatrix} a + b \\ c + d \\ a + c \\ b + d \end{pmatrix}.$$

Admissible attenuation vectors satisfy $x \in \mathbb{R}_{\ge 0}^4$. This operator is a finite linear CT design matrix in the sense of [finite CT design linearity](../finite-ct-design-agreement/ct-design-apply.md), with four pixel indicator basis functions and four axis-aligned ray integrals.

## Depends on

- [Monochromatic attenuation log ratio](../monochromatic-ct-attenuation/attenuation-log-ratio.md)
- [Finite CT design linearity](../finite-ct-design-agreement/ct-design-apply.md)

## Proof depends on

None.

## Sources

- G. T. Herman, *Fundamentals of Computerized Tomography: Image Reconstruction from Projections*, 2nd ed., Springer (2009), Chapter 1 and Chapter 11 (discrete pixel-grid ray-sum linear model), <https://doi.org/10.1007/978-1-84628-723-7>.
- G. T. Herman and A. Kuba (eds.), *Discrete Tomography: Foundations, Algorithms, and Applications*, Birkhäuser (1999), Chapter 1 (orthogonal row- and column-sum projections on grids), <https://doi.org/10.1007/978-1-4612-1568-4>.
