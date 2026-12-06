# Circular law for non-Hermitian i.i.d. random matrices

For an $N \times N$ random matrix $X_N$ with i.i.d. complex entries of mean $0$ and variance $1$, the empirical spectral distribution of $N^{-1/2} X_N$ converges almost surely weakly to the uniform probability measure on the unit disk $\{|z| \le 1\}$.

Let $(X_{ij})_{i, j \ge 1}$ be an infinite array of i.i.d. complex random variables with $\mathbb{E}[X_{11}] = 0$ and $\mathbb{E}[|X_{11}|^2] = 1$, and let $A_N = N^{-1/2} (X_{ij})_{1 \le i, j \le N}$. Let $\mu_{A_N} = N^{-1} \sum_{k=1}^N \delta_{\lambda_k(A_N)}$ denote the empirical spectral distribution of the complex eigenvalues of $A_N$. Then almost surely as $N \to \infty$, $\mu_{A_N}$ converges weakly to the **circular law** $\mu_{\mathrm{circ}}$, the uniform probability measure on the closed unit disk:

$$
\mu_{\mathrm{circ}}(dz) = \frac{1}{\pi} \mathbf{1}_{\{|z| \le 1\}}\, d\operatorname{Leb}_{\mathbb{C}}(z).
$$

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)
- [Girko's Hermitization identity](girko-hermitization-identity.md)
- [The logarithmic potential recovers its measure](laplacian-of-the-logarithmic-potential.md)
- [Marchenko–Pastur theorem for sample covariance matrices](marchenko-pastur-law-for-sample-covariance.md)

## Expansion

Decompose the Tao–Vu circular law proof into four self-contained stages:
1. **Replacement principle:** show that two matrix ensembles with matching first two moments whose shifted singular-value laws have uniformly integrable logarithms share the same limiting eigenvalue distribution.
2. **Complex Ginibre base case:** prove the circular law for i.i.d. standard complex Gaussian entries (via the exact determinantal eigenvalue density).
3. **Least singular value lower bound:** establish polynomial lower-tail bounds on $s_{\min}(X_N - z\sqrt{N}I)$ (Rudelson–Vershynin / Tao–Vu Littlewood–Offord theory) to control the $\log x$ singularity at $x = 0$.
4. **Medium singular values and uniform integrability:** combine Talagrand distance bounds to random subspaces with Girko's Hermitization to verify uniform integrability of $\log$ against $\nu_{A_N - zI}$ for Lebesgue-almost every $z \in \mathbb{C}$.

## Sources

- T. Tao and V. Vu, *Random matrices: universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065, Theorem 1.10, [Project Euclid](https://doi.org/10.1214/10-AOP534).
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.8, Theorem 2.8.3.
