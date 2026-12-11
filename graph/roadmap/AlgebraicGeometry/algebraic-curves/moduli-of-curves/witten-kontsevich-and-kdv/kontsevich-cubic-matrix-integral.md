# Kontsevich's cubic Hermitian matrix integral

Kontsevich's matrix integral is the normalized formal Gaussian expectation of $\exp(\frac{i}{6} \operatorname{Tr} X^3)$ over $N \times N$ Hermitian matrices $X$ with quadratic weight $\exp(-\frac{1}{2} \operatorname{Tr}(\Lambda X^2))$, whose perturbative Feynman expansion sums over all trivalent ribbon graphs.

Let $\mathcal{H}_N$ be the real vector space of $N \times N$ Hermitian matrices, and let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ be a positive definite diagonal matrix. Define the normalized Gaussian probability measure on $\mathcal{H}_N$ with quadratic form $\frac{1}{2}\operatorname{Tr}(\Lambda X^2) = \frac{1}{2}\sum_{a,b=1}^N \frac{\lambda_a + \lambda_b}{2} |X_{ab}|^2$:

$$d\mu_\Lambda(X) := c_N(\Lambda)^{-1} \exp\!\left(-\frac{1}{2} \operatorname{Tr}(\Lambda X^2)\right) dX, \qquad c_N(\Lambda) := \int_{\mathcal{H}_N} \exp\!\left(-\frac{1}{2} \operatorname{Tr}(\Lambda X^2)\right) dX.$$

The **Kontsevich formal matrix integral** (matrix Airy function) is the formal asymptotic series in $\Lambda^{-1}$ obtained by expanding $\exp\bigl(\frac{i}{6} \operatorname{Tr}(X^3)\bigr)$ term by term under Wick's theorem:

$$Z_K(\Lambda) := \int_{\mathcal{H}_N} \exp\!\left(\frac{i}{6} \operatorname{Tr}(X^3)\right) d\mu_\Lambda(X) \sim \sum_{\Gamma} \frac{(i/2)^{|V(\Gamma)|}}{|\operatorname{Aut}(\Gamma)|} \sum_{f \colon F(\Gamma) \to \{1, \dots, N\}} \prod_{e \in E(\Gamma)} \frac{2}{\lambda_{f(i(e))} + \lambda_{f(j(e))}},$$

where the sum runs over all (possibly disconnected) trivalent ribbon graphs $\Gamma$, and $\log Z_K(\Lambda)$ sums over connected trivalent ribbon graphs. Under the **Miwa parametrization**

$$t_k(\Lambda) := -(2k - 1)!! \operatorname{Tr}\!\left(\Lambda^{-(2k+1)}\right) \qquad (k \ge 0),$$

the trace variables $t_0, t_1, \dots, t_{N-1}$ are algebraically independent for large $N$.

## Depends on

- [Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections](kontsevich-combinatorial-psi-class-formula.md)

## Proof depends on

- [Kontsevich's combinatorial ribbon-graph formula for $\psi$-class intersections](kontsevich-combinatorial-psi-class-formula.md)

## Sources

- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §1.2 and §4.1, pp. 4–5 and 15–17, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of Mathematical Sciences 141, Springer, 2004, Chapter 4, §4.3–§4.4, pp. 247–258, [https://doi.org/10.1007/978-3-540-38361-1](https://doi.org/10.1007/978-3-540-38361-1).
