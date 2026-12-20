# An unbiased estimator of a positively homogeneous estimand in the normal shift model forces linearity

Let $J$ be a symmetric positive definite $k \times k$ matrix and let $\varphi(z) = (2\pi)^{-k/2} (\det J)^{1/2} \exp(-z'Jz/2)$, $z \in \mathbb R^k$, the density of $N(0, J^{-1})$. For $h \in \mathbb R^k$ let $P_h$ be the law on $\mathbb R^k \times [0, 1]$ of $(Z, U)$ with $Z \sim N(h, J^{-1})$, that is with density $\varphi(z - h)$, and $U$ uniform on $[0, 1]$ independent of $Z$; write $E_h$ for expectation under $P_h$. A _randomized estimator_ is a Borel function $T : \mathbb R^k \times [0, 1] \to \mathbb R$. A function $\dot\kappa : \mathbb R^k \to \mathbb R$ is _positively homogeneous_ if $\dot\kappa(\gamma h) = \gamma\, \dot\kappa(h)$ for all $\gamma \ge 0$ and $h \in \mathbb R^k$.

**Theorem.** Let $\dot\kappa$ be positively homogeneous, and let $T$ be a randomized estimator that is unbiased for $\dot\kappa$: for every $h \in \mathbb R^k$, $E_h|T(Z, U)| < \infty$ and $E_h\, T(Z, U) = \dot\kappa(h)$. Then $\dot\kappa$ is linear: $\dot\kappa(h) = h' J m$ for every $h$, where $m = E_0\{T(Z, U)\, Z\}$, which exists.

## Expansion

Proof prerequisites:

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integrating out $U$.
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): applied, as its card explains, to $|f_n - f| \le 2g$ along every sequence $\gamma_n \downarrow 0$, which gives the limit as $\gamma \downarrow 0$.

## Sources

- K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable functionals", *Econometrica* 80(4):1769–1790, 2012, <https://doi.org/10.3982/ECTA8681>: Section 3.2, Proposition 1(a), and the Appendix, proof of Proposition 1(a).
