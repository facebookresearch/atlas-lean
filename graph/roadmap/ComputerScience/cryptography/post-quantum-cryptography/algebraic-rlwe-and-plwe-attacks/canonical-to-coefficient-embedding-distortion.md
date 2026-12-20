# Canonical-to-coefficient embedding distortion between Ring-LWE and Poly-LWE

For a monogenic number field $K = \mathbb{Q}(\alpha)$ with minimal polynomial $f$ of degree $n$, the linear change of basis between the power basis and the Minkowski canonical embedding is the Vandermonde matrix $V_f$, whose condition number $\kappa_2(V_f) = \|V_f\|_2 \|V_f^{-1}\|_2$ governs the error-width distortion between Ring-LWE and Poly-LWE.

Let $K = \mathbb{Q}(\alpha)$ be a number field of degree $n$ with monic minimal polynomial $f(x) \in \mathbb{Z}[x]$ whose complex roots are $\alpha_1, \dots, \alpha_n \in \mathbb{C}$, and suppose $K$ is monogenic with $\mathcal{O}_K = \mathbb{Z}[\alpha]$. Let $\sigma : K \hookrightarrow \mathbb{C}^n$ be the canonical (Minkowski) embedding $\sigma(g(\alpha)) = (g(\alpha_1), \dots, g(\alpha_n))$.

In the power basis $\{1, \alpha, \dots, \alpha^{n-1}\}$, $\sigma$ is represented by the $n \times n$ **Vandermonde matrix** $V_f = (\alpha_i^{j-1})_{1 \le i, j \le n}$, which is invertible since $f$ is separable. Its spectral norm $\|V_f\|_2$ and condition number $\kappa_2(V_f) = \|V_f\|_2 \|V_f^{-1}\|_2$ satisfy:

1. **Error-width transfer:** Transforming a spherical Gaussian error distribution of parameter $r$ from the canonical embedding (Ring-LWE) to the coefficient embedding (Poly-LWE) stretches the covariance singular values by factors bounded between $\|V_f\|_2^{-1}$ and $\|V_f^{-1}\|_2$; in particular, when $\kappa_2(V_f)$ is polynomial in $n$, Ring-LWE and Poly-LWE are polynomial-time equivalent up to a factor $\kappa_2(V_f)$ in the error width.
2. **Power-of-two cyclotomics:** For $f(x) = x^{2^k} + 1$ ($n = 2^k$), $V_f / \sqrt{n}$ is unitary, so $\|V_f\|_2 = \sqrt{n}$, $\|V_f^{-1}\|_2 = 1/\sqrt{n}$, and $\kappa_2(V_f) = 1$ (zero distortion). By contrast, for general non-cyclotomic polynomials, $\kappa_2(V_f)$ can grow exponentially in $n$ as governed by the Mahler measure and root geometry of $f$.

## Depends on

- [Polynomial Learning With Errors (Poly-LWE)](polynomial-learning-with-errors.md)
- [Hardness of Ring-LWE from worst-case problems on ideal lattices](../../public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/ring-lwe-hardness.md)

## Proof depends on

- [Polynomial Learning With Errors (Poly-LWE)](polynomial-learning-with-errors.md)

## Expansion

Break down into: (1) Vandermonde matrix invertibility for separable irreducible $f \in \mathbb{Z}[x]$; (2) spectral norm bounds on linear transformations of continuous/discrete Gaussians; (3) exact unitarity of $V_{x^{2^k}+1} / \sqrt{2^k}$ via the twisted DFT; (4) lower bounds on $\kappa_2(V_f)$ from Mahler measure / roots away from the unit circle.

## Sources

- M. Rosca, D. Stehlé, and A. Wallet, "On the Ring-LWE and Polynomial-LWE problems", in *EUROCRYPT 2018*, Lecture Notes in Computer Science 10820, Springer, 2018, pp. 146–173, [doi:10.1007/978-3-319-78381-9_6](https://doi.org/10.1007/978-3-319-78381-9_6), Section 3.
- R. Blanco-Chacón, "On the RLWE/PLWE equivalence for cyclotomic number fields", *Applicable Algebra in Engineering, Communication and Computing* **33** (2022), 53–71, [doi:10.1007/s00200-020-00434-0](https://doi.org/10.1007/s00200-020-00434-0).
