# Marchenko–Pastur distribution and its Stieltjes transform

For aspect ratio $c > 0$, the Marchenko–Pastur law $\mu_c$ is the probability measure on $[0, \infty)$ with density $(2\pi c x)^{-1}\sqrt{(\lambda_+ - x)(x - \lambda_-)}$ on $[\lambda_-, \lambda_+]$ and an atom $(1 - c^{-1})_+ \delta_0$ when $c > 1$.

Fix an aspect-ratio parameter $c \in (0, \infty)$ and set the spectral edges $\lambda_- = (1 - \sqrt{c})^2$ and $\lambda_+ = (1 + \sqrt{c})^2$. The **Marchenko–Pastur distribution** $\mu_c$ is the compactly supported probability measure on $[0, \infty)$ defined by

$$
\mu_c(dx) := \max\left(1 - \frac{1}{c}, 0\right) \delta_0(dx) + \frac{\sqrt{(\lambda_+ - x)(x - \lambda_-)}}{2\pi c x}\, \mathbf{1}_{[\lambda_-, \lambda_+]}(x)\, dx.
$$

Note that when $c = 1$, $\lambda_- = 0$ and the singularity $x^{-1/2}$ at $0$ is integrable; when $c > 1$, the point mass at $0$ accounts for the $p - n$ zero eigenvalues of a $p \times n$ sample covariance matrix. For $z \in \mathbb{C}_+$, the Stieltjes transform $m_c(z) = \int (x - z)^{-1}\, d\mu_c(x)$ is the unique Herglotz solution ($\operatorname{Im} m_c(z) > 0$) of

$$
c z\, m_c(z)^2 + (z + c - 1)\, m_c(z) + 1 = 0.
$$

## Depends on

- [Stieltjes transform, Stieltjes–Perron inversion, and weak-convergence criterion](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Stieltjes transform, Stieltjes–Perron inversion, and weak-convergence criterion](stieltjes-transform-and-inversion.md)

## Sources

- Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed., Springer Series in Statistics, Springer (2010), [Springer](https://link.springer.com/book/10.1007/978-1-4419-0661-8), Chapter 3, Section 3.1, Equation (3.1.1) and Lemma 3.11.
- V. A. Marchenko and L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*, Mat. Sb. (N.S.) 72 (1967), 507–536, [Math. USSR Sb. translation](https://doi.org/10.1070/SM1967v001n04ABEH001994).
