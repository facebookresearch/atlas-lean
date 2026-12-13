# Panel data models with interactive fixed effects

In a panel regression whose error contains unobserved common factors with unit-specific loadings, correlated arbitrarily with the regressors, the least squares estimator that minimizes over the slope, the factors and the loadings jointly is consistent as $N$ and $T$ grow and converges at rate $\sqrt{NT}$ when $N$ and $T$ are comparable, under weak serial and cross-sectional dependence of the idiosyncratic errors.

## Idea

Given the slope, the residual matrix has a pure factor structure, so concentrating out the loadings leaves a principal components problem for the factors; given the factors, the slope is least squares after projecting out the factor space. The estimator alternates between the two, and its first-order conditions characterize it. The factors and loadings are identified only up to a rotation, which the normalizations $F'F/T = I_r$ and diagonal $\Lambda'\Lambda$ reduce to column signs, while the slope is identified when no combination of the regressors can be absorbed into a factor structure.

## Statements

- [Consistency and convergence rate of the interactive fixed effects estimator](consistency-and-rate-for-interactive-effects.md)
- [Panel data models with interactive fixed effects](interactive-fixed-effects-model.md): the model, the estimator and Assumptions A–D
- [Identification of factors and loadings under the normalizations](identification-under-the-factor-normalizations.md)
- [Concentrated least squares for interactive fixed effects](concentrated-least-squares-for-interactive-effects.md)

## Sources

- J. Bai, "Panel data models with interactive fixed effects", *Econometrica* 77(4):1229–1279, 2009, <https://doi.org/10.3982/ECTA6135>, Sections 1–5 and Appendix A.
