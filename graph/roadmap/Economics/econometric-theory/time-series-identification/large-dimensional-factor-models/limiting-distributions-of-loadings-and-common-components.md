# Limiting distributions of estimated factor loadings and common components

In an [approximate factor model of large dimensions](approximate-factor-model-and-principal-components.md), let $H = (\Lambda^{0\prime}\Lambda^0/N)(F^{0\prime}\tilde F/T)V_{NT}^{-1}$ and $Q$ be as in [the theorem on estimated factors](asymptotic-normality-of-estimated-factors.md), and let $\tilde\lambda_i$ be the $i$th row of $\tilde\Lambda$, written as a column. Limits are taken as $N, T \to \infty$ jointly along any sequence satisfying the stated rate condition.

**Theorem.**

1. Under Assumptions A–G, let $S_{NT}$ be diagonal matrices with entries $\pm 1$ such that $S_{NT}\tilde F'F^0/T \to Q$ in probability (they exist by that theorem). Then, for each $i$:
   - if $\sqrt T / N \to 0$, then $\sqrt T\, S_{NT}(\tilde\lambda_i - H^{-1}\lambda^0_i)$ converges in distribution to $N(0, (Q')^{-1}\Phi_iQ^{-1})$;
   - if $\liminf \sqrt T / N \ge \tau > 0$, then $N(\tilde\lambda_i - H^{-1}\lambda^0_i) = O_p(1)$.
2. Under Assumptions A–F, fix $i$ and $t$ with $\lambda^0_i \ne 0$ and $\Gamma_t$ positive definite, and put

    $$
    V_{it} = \lambda^{0\prime}_i\Sigma_\Lambda^{-1}\Gamma_t\Sigma_\Lambda^{-1}\lambda^0_i,
    $$

    which is positive, and $W_{it} = F^{0\prime}_t\Sigma_F^{-1}\Phi_i\Sigma_F^{-1}F^0_t$. Then $(V_{it}/N + W_{it}/T)^{-1/2}(\tilde C_{it} - C^0_{it})$ converges in distribution to $N(0, 1)$ as $N, T \to \infty$ jointly along any sequence, with no restriction on the relative rates of $N$ and $T$.

Part 2 is the source's Theorem 3 stated with the population quantities $V_{it}$ and $W_{it}$ and under the added conditions $\lambda^0_i \ne 0$ and $\Gamma_t$ positive definite; the source's version with estimated $V_{it}$ and $W_{it}$ is not stated here.

## Depends on

- [Approximate factor models of large dimensions and their principal components estimator](approximate-factor-model-and-principal-components.md)
- [Asymptotic normality of principal components estimates of the factors](asymptotic-normality-of-estimated-factors.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>: Sections 3.2–3.3, Theorems 2 and 3; Appendix B.
