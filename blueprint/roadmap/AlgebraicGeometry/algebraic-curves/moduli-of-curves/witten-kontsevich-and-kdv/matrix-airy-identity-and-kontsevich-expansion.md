# Kontsevich's matrix Airy identity and identification with Witten's free energy

In Miwa coordinates $t_k = -(2k - 1)!! \operatorname{Tr}(\Lambda^{-(2k+1)})$, the logarithm of Kontsevich's formal matrix integral equals Witten's free energy $F(t_0, t_1, \dots)$ to all orders as $N \to \infty$, and $Z_K(\Lambda)$ admits an exact determinantal representation in terms of Airy functions.

Specifically, let $Z_K(\Lambda)$ be Kontsevich's cubic Hermitian matrix integral (whose Feynman expansion assigns each connected trivalent ribbon graph of genus $g$ with $n$ faces $|V| = 4g - 4 + 2n$ vertices and $|E| = 6g - 6 + 3n$ edges):

1. **Identification with Witten's free energy**: summing Kontsevich's Main Identity over all face assignments $f \colon \{1, \dots, n\} \to \{1, \dots, N\}$ and taking the connected logarithm gives, as an identity of formal series in the Miwa variables $t_k(\Lambda) = -(2k - 1)!! \operatorname{Tr}(\Lambda^{-(2k+1)})$ (valid to arbitrarily high degree as $N \to \infty$),

$$\log Z_K(\Lambda) = F\bigl(t_0(\Lambda), t_1(\Lambda), \dots\bigr) = \sum_{g \ge 0} F_g\bigl(t_0(\Lambda), t_1(\Lambda), \dots\bigr);$$

2. **Matrix Airy determinantal formula**: shifting $Y = X + i\Lambda$ and applying the Harish-Chandra–Itzykson–Zuber angular integral over $U(N)$ reduces $Z_K(\Lambda)$ (with distinct positive eigenvalues $\lambda_1, \dots, \lambda_N$) to the ratio of determinants

$$Z_K(\Lambda) = \frac{\det\!\left[ \Phi_{j-1}(\lambda_k) \right]_{1 \le j, k \le N}}{\Delta(\lambda)},$$

where $\Delta(\lambda) = \prod_{1 \le j < k \le N} (\lambda_k - \lambda_j)$ is the Vandermonde determinant and $\Phi_m(\lambda) = \sqrt{\frac{\lambda}{\pi}} e^{\frac{2}{3}\lambda^3} \int_{-\infty}^{\infty} (-i y)^m e^{i(y^3 / 3 + \lambda^2 y)}\, dy$ (interpreted as an oscillatory Airy integral or steepest-descent contour integral around the saddle $y = i\lambda$, so $\Phi_m(\lambda) = \lambda^m(1 + O(\lambda^{-3}))$ as $\lambda \to \infty$) has an explicit asymptotic expansion in $\lambda^{-1}$ obtained from derivatives of the classical Airy function $\operatorname{Ai}(\lambda^2)$.

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)
- [Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections](kontsevich-combinatorial-psi-class-formula.md)
- [Kontsevich's cubic Hermitian matrix integral](kontsevich-cubic-matrix-integral.md)

## Proof depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)
- [Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections](kontsevich-combinatorial-psi-class-formula.md)
- [Kontsevich's cubic Hermitian matrix integral](kontsevich-cubic-matrix-integral.md)

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §4.1–§4.3, Proposition 4.1, pp. 15–21, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- E. Looijenga, *Intersection theory on Deligne–Mumford compactifications (after Witten and Kontsevich)*, Astérisque 216 (1993), §4, pp. 206–211, [https://www.numdam.org/item/SB_1992-1993__35__187_0/](https://www.numdam.org/item/SB_1992-1993__35__187_0/).
