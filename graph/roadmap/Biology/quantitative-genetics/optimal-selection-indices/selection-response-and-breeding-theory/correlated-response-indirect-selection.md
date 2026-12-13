# Correlated response and efficiency of indirect selection

Selecting on one trait changes a genetically correlated second trait by intensity times both square-root heritabilities times the additive genetic correlation times its phenotypic standard deviation; indirect selection beats direct selection exactly when a simple inequality holds.

Let $X=A_X+E_X$ and $Y=A_Y+E_Y$ with breeding values $(A_X,A_Y)$ independent of the environmental deviations $(E_X,E_Y)$, additive variances $\sigma_{A_X}^2,\sigma_{A_Y}^2>0$, heritabilities $h_X^2,h_Y^2\in(0,1]$, phenotypic standard deviations $\sigma_{P_X},\sigma_{P_Y}>0$ and additive genetic correlation $r_A$; let $(A_Y,X)$ and $(A_Y,Y)$ be jointly normal, let truncation selection on $X$ have intensity $i_X\ge0$ and on $Y$ intensity $i_Y>0$, and measure response as the change in mean breeding value of the selected parents.

**Theorem (Falconer; Searle, 1965).** Under the hypotheses above, since $\operatorname{Cov}(A_Y,X)=\operatorname{Cov}(A_Y,A_X)$, the correlated response of $Y$ to selection on $X$ and its ratio to the direct response are

$$
CR_Y=i_X\,h_X\,h_Y\,r_A\,\sigma_{P_Y},\qquad \frac{CR_Y}{R_Y}=\frac{i_X\,r_A\,h_X}{i_Y\,h_Y}.
$$

Hence indirect selection is more efficient than direct selection if and only if $i_Xr_Ah_X>i_Yh_Y$; an environmental correlation between the traits does not enter.

## Depends on

None.

## Proof depends on

- [Breeder's equation](../../breeder-s-equation/response-eq.md)
- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bivariate breeding values and genetic correlation r_A.
2. Regression of Y breeding value on X phenotype.
3. Ratio CR_Y/R_Y and the efficiency criterion.

## Sources

- [S. R. Searle, *The value of indirect selection: I. Mass selection*, Biometrics 21 (1965), 682-707](https://doi.org/10.2307/2528550)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
