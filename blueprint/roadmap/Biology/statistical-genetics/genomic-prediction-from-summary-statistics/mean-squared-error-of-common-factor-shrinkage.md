# Mean squared error of common-factor shrinkage

This page is about marker effect estimates from a training sample that are all multiplied by the same positive factor before they are used in a polygenic score. It answers how this shrinkage changes the per-marker mean squared error, for which factors it helps, and which factor is best.

Over markers $i = 1, \dots, m$, the effects $\beta_{i1}$ on a trait are random with $\mathbb{E}\beta_{i1} = 0$ and $\operatorname{Var}\beta_{i1} = \sigma_1^2$. They are estimated in a training sample of size $n_1$ as $\hat\beta_{i1} = \beta_{i1} + \epsilon_{i1}$, with $\mathbb{E}\epsilon_{i1} = 0$ and $\operatorname{Var}\epsilon_{i1} = n_1^{-1}$, independent of the effects. Shrinking by a common factor $A > 0$ replaces each $\hat\beta_{i1}$ by $A\hat\beta_{i1}$. The per-marker mean squared error (MSE) of an estimate $b$ of $\beta_{i1}$ is $\mathbb{E}[(b - \beta_{i1})^2]$. Under the normal prior $\beta_{i1} \sim N(0, \sigma_1^2)$, with $\hat\beta_{i1}$ given $\beta_{i1}$ normal with mean $\beta_{i1}$ and variance $n_1^{-1}$, the posterior mean of $\beta_{i1}$ is $A\hat\beta_{i1}$ with the posterior-mean factor $A = \sigma_1^2/(\sigma_1^2 + n_1^{-1})$.

**Theorem.** Shrinking all estimates by a common factor $A > 0$ changes the per-marker mean squared error by
$$\mathbb{E}\big[(A\hat\beta_{i1} - \beta_{i1})^2\big] - \mathbb{E}\big[(\hat\beta_{i1} - \beta_{i1})^2\big] = (A-1)\big[(A+1)(\sigma_1^2 + n_1^{-1}) - 2\sigma_1^2\big],$$
so the MSE is reduced exactly for $\dfrac{\sigma_1^2 - n_1^{-1}}{\sigma_1^2 + n_1^{-1}} < A < 1$, and minimized by the posterior-mean factor $A = \sigma_1^2/(\sigma_1^2 + n_1^{-1})$, where it equals $\sigma_1^2 n_1^{-1}/(\sigma_1^2 + n_1^{-1})$. Not every $A > 0$ helps: $A = 2$ increases the MSE by $\sigma_1^2 + 3n_1^{-1}$.

## Depends on

- [Effect-estimate model for polygenic score accuracy](prsmodel.md)

## Proof depends on

None.

## Sources

- F. Dudbridge, "Power and predictive accuracy of polygenic risk scores", PLoS Genetics 9 (2013), e1003348, Methods, "Shrinkage estimation", <https://doi.org/10.1371/journal.pgen.1003348> (PMC3605113).
