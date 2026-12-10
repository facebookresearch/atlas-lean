# Asymptotic normality of principal components estimates of the factors

In an [approximate factor model of large dimensions](approximate-factor-model-and-principal-components.md), let $V = \mathrm{diag}(v_1, \dots, v_r)$ with $v_1 > \dots > v_r > 0$ the eigenvalues of $\Sigma_\Lambda^{1/2}\Sigma_F\Sigma_\Lambda^{1/2}$, let $\Upsilon$ be a matrix of corresponding orthonormal eigenvectors, and put $Q = V^{1/2}\Upsilon'\Sigma_\Lambda^{-1/2}$.

**Theorem.**

1. Under Assumptions A–D and G, as $N, T \to \infty$ jointly along any sequence, there are diagonal matrices $S_{NT}$ with entries $\pm 1$, which change the signs of the columns of $\tilde F$ (eigenvectors are determined only up to sign), such that $S_{NT}\tilde F'F^0/T \to Q$ in probability; and $Q$ is invertible.
2. Under Assumptions A–G, let $H = (\Lambda^{0\prime}\Lambda^0/N)(F^{0\prime}\tilde F/T)V_{NT}^{-1}$, which is invertible with probability tending to one. As $N, T \to \infty$ jointly along any sequence satisfying the stated rate condition:
    - if $\sqrt N / T \to 0$, then for each $t$,

        $$
        \sqrt N\,(\tilde F_t - H'F^0_t) = V_{NT}^{-1}(\tilde F'F^0/T)\, N^{-1/2}\sum_i \lambda^0_i e_{it} + o_p(1),
        $$

        which converges in distribution to $N(0, V^{-1}Q\Gamma_tQ'V^{-1})$;

    - if $\liminf \sqrt N / T \ge \tau > 0$, then $T(\tilde F_t - H'F^0_t) = O_p(1)$.

So the factors are estimated, up to the rotation $H$, at the rate $\min\{\sqrt N, T\}$, and are asymptotically normal whenever $\sqrt N / T \to 0$.

## Depends on

- [Approximate factor models of large dimensions and their principal components estimator](approximate-factor-model-and-principal-components.md)
- [Principal components solve the factor least squares problem](principal-components-solve-the-least-squares-problem.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>: Section 3, Proposition 1 and Theorem 1; Appendices A and B.
