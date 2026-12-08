# Common-factor shrinkage leaves R² unchanged

This page is about polygenic scores whose marker effect estimates are all multiplied by the same positive factor, as a normal-prior posterior mean does. It answers how this shrinkage changes the variance of a second trait explained by the score and the power of the association test of the score.

Let $G = (G_1, \dots, G_m)$ be independent standardized markers and let $Y_1 = \sum_{i=1}^{m}\beta_{i1}G_i + E_1$ and $Y_2 = \sum_{i=1}^{m}\beta_{i2}G_i + E_2$ be two traits, with errors independent of $G$. Over markers, the effects on $Y_1$ are random with mean zero and variance $\sigma_1^2$. They are estimated in a training sample of size $n_1$ as $\hat\beta_{i1} = \beta_{i1} + \epsilon_{i1}$, with $\mathbb{E}\epsilon_{i1} = 0$ and $\operatorname{Var}\epsilon_{i1} = n_1^{-1}$. In an independent target sample, form the polygenic score $\hat S = \sum_{i=1}^{m}\hat\beta_{i1}G_i$. $R^2$ is the squared correlation between the score and $Y_2$. The association test of the score is the test of association between the score and $Y_2$ in the target sample, and its power is the probability that it rejects. Shrinking by a common factor $A$ replaces each $\hat\beta_{i1}$ by $A\hat\beta_{i1}$, so the score becomes $A\hat S$. Under the normal prior $\beta_{i1} \sim N(0, \sigma_1^2)$, with $\hat\beta_{i1}$ given $\beta_{i1}$ normal with mean $\beta_{i1}$ and variance $n_1^{-1}$, the posterior mean of $\beta_{i1}$ is $A\hat\beta_{i1}$ with $A = \sigma_1^2/(\sigma_1^2 + n_1^{-1})$.

**Theorem.** Shrinking all estimates by a common factor $A > 0$, as in the normal-prior posterior mean $A\hat\beta_{i1}$ with $A = \sigma_1^2/(\sigma_1^2 + n_1^{-1})$, leaves $R^2$ (and the power of the association test of the score) unchanged.

## Depends on

- [Cross-trait polygenic score: variance explained](cross-trait-polygenic-score-variance-explained.md)

## Proof depends on

- [Cross-trait polygenic score: variance explained](cross-trait-polygenic-score-variance-explained.md)

## Expansion

A correlation is invariant under positive rescaling of either variable, which gives this result.

## Sources

- F. Dudbridge, "Power and predictive accuracy of polygenic risk scores", PLoS Genetics 9 (2013), e1003348, Methods, "Shrinkage estimation", <https://doi.org/10.1371/journal.pgen.1003348> (PMC3605113).
