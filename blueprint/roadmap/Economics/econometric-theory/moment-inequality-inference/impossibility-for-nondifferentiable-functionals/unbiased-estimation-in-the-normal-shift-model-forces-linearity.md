# An unbiased estimator of a positively homogeneous estimand in the normal shift model forces linearity

Let $J$ be a symmetric positive definite $k \times k$ matrix and let $\varphi(z) = (2\pi)^{-k/2} (\det J)^{1/2} \exp(-z'Jz/2)$, $z \in \mathbb R^k$, the density of $N(0, J^{-1})$. For $h \in \mathbb R^k$ let $P_h$ be the law on $\mathbb R^k \times [0, 1]$ of $(Z, U)$ with $Z \sim N(h, J^{-1})$, that is with density $\varphi(z - h)$, and $U$ uniform on $[0, 1]$ independent of $Z$; write $E_h$ for expectation under $P_h$. A *randomized estimator* is a Borel function $T : \mathbb R^k \times [0, 1] \to \mathbb R$. A function $\dot\kappa : \mathbb R^k \to \mathbb R$ is *positively homogeneous* if $\dot\kappa(\gamma h) = \gamma\, \dot\kappa(h)$ for all $\gamma \ge 0$ and $h \in \mathbb R^k$.

**Theorem.** Let $\dot\kappa$ be positively homogeneous, and let $T$ be a randomized estimator that is unbiased for $\dot\kappa$: for every $h \in \mathbb R^k$, $E_h|T(Z, U)| < \infty$ and $E_h\, T(Z, U) = \dot\kappa(h)$. Then $\dot\kappa$ is linear: $\dot\kappa(h) = h' J m$ for every $h$, where $m = E_0\{T(Z, U)\, Z\}$, which exists.

**Proof.** *Reduction to $Z$.* Since $\varphi(z - h) = \varphi(z)\, e^{h'Jz - h'Jh/2}$ is positive, a set of $z$ is null for one $N(h, J^{-1})$ exactly when it is Lebesgue null. By Tonelli's theorem, $\int_0^1 |T(z, u)|\, du < \infty$ for almost every $z$; put $t(z) = \int_0^1 T(z, u)\, du$ there and $t(z) = 0$ elsewhere. By Fubini's theorem, for every $h$,

$$
E_h\, T(Z, U) = \int t(z)\, \varphi(z)\, e^{h'Jz - h'Jh/2}\, dz, \qquad \int |t(z)|\, \varphi(z)\, e^{h'Jz}\, dz \le e^{h'Jh/2}\, E_h|T(Z, U)| < \infty. \qquad (*)
$$

*Integrability of $t(z)\, z$.* For each coordinate $j$, put $v = J^{-1} e_j$, so that $v'Jz = z_j$. Since $|z_j| \le e^{z_j} + e^{-z_j}$, (*) at $h = \pm v$ gives $\int |t(z)|\, |z_j|\, \varphi(z)\, dz < \infty$. Hence $m = \int t(z)\, z\, \varphi(z)\, dz = E_0\{T(Z, U) Z\}$ exists.

*Directional derivative at $0$.* Fix $h$ and put $s(z) = h'Jz$. Positive homogeneity with $\gamma = 0$ gives $\dot\kappa(0) = 0$, so $\int t\, \varphi = E_0 T = 0$. For $\gamma \in (0, 1]$, unbiasedness, homogeneity and (*) give

$$
\dot\kappa(h) = \frac{\dot\kappa(\gamma h)}{\gamma} = e^{-\gamma^2 h'Jh/2} \int t(z)\, \varphi(z)\, \frac{e^{\gamma s(z)} - 1}{\gamma}\, dz.
$$

As $\gamma \downarrow 0$, the integrand converges pointwise to $t(z) \varphi(z) s(z)$. It is dominated by $|t(z)| \varphi(z) (e^{2 s(z)} + e^{-2 s(z)})$, which is integrable by (*) at $\pm 2h$: indeed

$$
|e^{\gamma s} - 1| / \gamma \le |s|\, e^{\gamma |s|} \le |s|\, e^{|s|} \le e^{2|s|} \le e^{2s} + e^{-2s},
$$

using the mean value theorem and $|s| \le e^{|s|}$. By dominated convergence, and since $e^{-\gamma^2 h'Jh/2} \to 1$,

$$
\dot\kappa(h) = \int t(z)\, \varphi(z)\, h'Jz\, dz = h'J m,
$$

by linearity of the integral and the integrability of $t(z) z$. So $\dot\kappa$ is the linear function $h \mapsto (Jm)'h$.

The source states this as part (a) of its Proposition 1, for $Z \sim N(h, J_0^{-1})$ with $J_0$ the Fisher information of its Assumption 1(b); its proof in the Appendix also differentiates at $0$ along rays. The proof above is written out here.

## Depends on

None.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md) and [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): integrating out $U$.
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): applied, as its card explains, to $|f_n - f| \le 2g$ along every sequence $\gamma_n \downarrow 0$, which gives the limit as $\gamma \downarrow 0$.

## Sources

- K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable functionals", *Econometrica* 80(4):1769–1790, 2012, <https://doi.org/10.3982/ECTA8681>: Section 3.2, Proposition 1(a), and the Appendix, proof of Proposition 1(a).
