# Consistency and convergence rate of the interactive fixed effects estimator

In the [interactive fixed effects model](interactive-fixed-effects-model.md) with true values $(\beta^0, F^0)$, let $(\hat\beta, \hat F)$ be a measurable minimizer, assumed to exist, of

$$
S_{NT}(\beta, F) = \frac{1}{NT}\sum_{i=1}^N (Y_i - X_i\beta)'M_F(Y_i - X_i\beta) - \frac{1}{NT}\sum_{i=1}^N \varepsilon_i'M_{F^0}\varepsilon_i
$$

over $\beta$ and $F$ with $F'F/T = I_r$ (see [concentrated least squares](concentrated-least-squares-for-interactive-effects.md)), and write $P_A = A(A'A)^{-1}A'$.

**Theorem.** Under Assumptions A–D, as $N, T \to \infty$:

1. $\hat\beta - \beta^0 \to 0$ in probability;
2. $F^{0\prime}\hat F/T$ is invertible with probability tending to one, and $\|P_{\hat F} - P_{F^0}\| \to 0$ in probability;
3. if $T/N \to \rho > 0$, then $\sqrt{NT}(\hat\beta - \beta^0) = O_p(1)$.

## Depends on

- [Panel data models with interactive fixed effects](interactive-fixed-effects-model.md)
- [Concentrated least squares for interactive fixed effects](concentrated-least-squares-for-interactive-effects.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- J. Bai, "Panel data models with interactive fixed effects", *Econometrica* 77(4):1229–1279, 2009, <https://doi.org/10.3982/ECTA6135>: Section 5, Proposition 1 and Theorem 1; Appendix A.
