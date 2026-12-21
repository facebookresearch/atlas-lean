# Meromorphic continuation of the cutoff resolvent

For $P = -\Delta + V$ on $\mathbb{R}^n$ with real $V \in L^\infty_{\mathrm{comp}}(\mathbb{R}^n)$, the cutoff resolvent $\chi(P - \lambda^2)^{-1}\chi$ extends meromorphically from $\{\operatorname{Im}\lambda > 0\}$ across $[0, \infty)$ to $\mathbb{C}$ (odd $n$) or the logarithmic cover $\Lambda$ of $\mathbb{C} \setminus \{0\}$ (even $n$).

For $\operatorname{Im} \lambda > 0$, $\lambda^2 \notin [0, \infty)$, so the free resolvent $R_0(\lambda) = (-\Delta - \lambda^2)^{-1}$ maps $L^2(\mathbb{R}^n)$ to $H^2(\mathbb{R}^n)$ holomorphically in $\lambda$, and $R_V(\lambda) = (-\Delta + V - \lambda^2)^{-1}$ is meromorphic on $\{\operatorname{Im} \lambda > 0\}$ with poles only on $i(0, \infty)$ corresponding to negative $L^2$-eigenvalues of $P$.

**Theorem (Meromorphic continuation).** Let $V \in L^\infty_{\mathrm{comp}}(\mathbb{R}^n; \mathbb{R})$ and let $\chi \in C_c^\infty(\mathbb{R}^n)$ satisfy $\chi \equiv 1$ on $\operatorname{supp}(V)$.

1. **Odd dimensions ($n \ge 1$ odd).** The cutoff resolvent $\lambda \mapsto \chi R_V(\lambda) \chi$ (valued in bounded maps $L^2(\mathbb{R}^n) \to H^2(\mathbb{R}^n)$) continues meromorphically from $\{\operatorname{Im} \lambda > 0\}$ to $\mathbb{C}$ with finite-rank Laurent polar parts, and $R_V(\lambda)$ continues as a meromorphic family from $L^2_{\mathrm{comp}}(\mathbb{R}^n)$ to $H^2_{\mathrm{loc}}(\mathbb{R}^n)$.
2. **Even dimensions ($n \ge 2$ even).** The same family continues meromorphically from $\{0 < \arg \lambda < \pi\}$ to the logarithmic Riemann surface $\Lambda$ covering $\mathbb{C} \setminus \{0\}$, with finite-rank polar parts.

The continuation follows from the explicit outgoing Hankel-kernel continuation of $\chi R_0(\lambda) \chi$, compactness of $V R_0(\lambda) \chi$ on $L^2(\mathbb{R}^n)$, and analytic Fredholm theory applied to $I + V R_0(\lambda) \chi$.

## Depends on

- [Atkinson's compact-parametrix characterization](../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Atkinson's compact-parametrix characterization](../compact-and-fredholm/atkinson-compact-parametrix.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Fundamental solution of the Laplacian in dimension three](../../potential-theory/fundamental-solutions-of-the-laplacian/exists-fundamental-solution-laplacian.md)

## Sources

- Semyon Dyatlov and Maciej Zworski, *Mathematical Theory of Scattering Resonances*, Graduate Studies in Mathematics 200, American Mathematical Society, 2019, Theorems 2.2, 3.1, and 3.8 (odd $n$) and Chapter 4 (Theorem 4.4, even $n$), [DOI: 10.1090/gsm/200](https://doi.org/10.1090/gsm/200).
