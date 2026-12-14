# Inferential theory for approximate factor models of large dimensions

When both the number of series $N$ and the number of periods $T$ are large, principal components estimates of the factors and the loadings of an approximate factor model, which allows serial and cross-sectional dependence and heteroskedasticity in the idiosyncratic errors, are consistent and, up to a rotation, asymptotically normal: the factors at rate $\min\{\sqrt N, T\}$ and the loadings at rate $\min\{\sqrt T, N\}$. Under a positivity condition the estimated common components are asymptotically normal without any restriction relating $N$ and $T$.

## Idea

Principal components solve the factor model's least squares problem: concentrating out the loadings leaves the maximization of $\operatorname{tr}(F'XX'F)$, whose solution is given by the leading eigenvectors of $XX'$. With many series, cross-sectional averaging of the idiosyncratic errors makes the estimated factors close to a rotation of the true ones, and the remaining error is driven by a cross-sectional average to which a central limit theorem applies. Only the rotation is not identified, and the common components, which do not depend on it, are asymptotically normal.

## Statements

- [Asymptotic normality of principal components estimates of the factors](asymptotic-normality-of-estimated-factors.md)
- [Approximate factor models of large dimensions and their principal components estimator](approximate-factor-model-and-principal-components.md): the model, the estimator and Assumptions A–G
- [Principal components solve the factor least squares problem](principal-components-solve-the-least-squares-problem.md)
- [Limiting distributions of estimated factor loadings and common components](limiting-distributions-of-loadings-and-common-components.md)

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>, Sections 2–3 and Appendices A–B.
