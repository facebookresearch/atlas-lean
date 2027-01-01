# The optimal adjustment set minimizes asymptotic variance among valid adjustment sets

When the outcome is a descendant of a point treatment and a valid adjustment set exists, an explicit set built from the parents of the causal nodes gives the smallest asymptotic variance of the adjusted estimator.

**Theorem (optimal adjustment set).** Let $G$ be a causal DAG with a single treatment $X$ and a single outcome $Y\in\operatorname{De}(X)\setminus\{X\}$, so that some directed path leads from $X$ to $Y$. Let $\operatorname{cn}(X,Y)$ be the vertices other than $X$ on directed paths from $X$ to $Y$, let $\operatorname{forb}(X,Y)$ be the forbidden set of the adjustment criterion, and set

$$
O(X,Y)=\operatorname{pa}\big(\operatorname{cn}(X,Y)\big)\setminus\big(\operatorname{forb}(X,Y)\cup\{X\}\big).
$$

If some valid adjustment set exists, then $O(X,Y)$ is a valid adjustment set, and: (i) in linear structural equation models with independent errors of finite variance and nondegenerate covariance of $(X,Z)$ for the sets compared, the ordinary least squares coefficient of $X$ in the regression of $Y$ on $(X,O)$ has asymptotic variance no larger than that of the corresponding coefficient for any other valid adjustment set $Z$; (ii) in nonparametric models with discrete $X$, positivity $P(X=x\mid Z)>0$ for the sets compared and square-integrable influence functions of the estimators compared, the nonparametric efficient estimator of $\mathbb E[Y\mid\mathrm{do}(x)]$ that adjusts for $O$ has asymptotic variance no larger than the efficient estimator adjusting for any other valid set. If $Y\notin\operatorname{De}(X)$, the causal effect is zero and no adjustment is needed; the formula for $O$ is not used in that case.

## Expansion

Both results compare two valid sets through conditional independences implied by $G$: replacing a valid set by one that drops instruments and adds precision variables decreases the residual variance of $Y$ given treatment and covariates and increases that of $X$, and $O$ dominates every other valid set in this order. The descendant assumption guarantees that $O$ blocks all back-door paths, which can fail when there are no causal nodes (for example $Z\to X$, $Z\to Y$ without $X\to Y$). A good expansion adds pages for causal nodes and the forbidden set, the variance comparison for adjusted estimators, and the efficient influence function of the adjusted mean.

## Depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [Double robustness of the AIPW score for the average treatment effect](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/augmented-inverse-probability-weighting-with-mis/integral-aipw-atescore.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)

## Proof depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [Double robustness of the AIPW score for the average treatment effect](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/augmented-inverse-probability-weighting-with-mis/integral-aipw-atescore.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [The generalized adjustment criterion is sound and complete for covariate adjustment](generalized-adjustment-criterion-is-complete.md)

## Sources

- L. Henckel, E. Perkovic, M. H. Maathuis, *Graphical criteria for efficient total effect estimation via adjustment in causal linear models*, Journal of the Royal Statistical Society Series B 84(2):579-599, 2022. Section 3 (the optimal adjustment set O). <https://doi.org/10.1111/rssb.12451>
- A. Rotnitzky, E. Smucler, *Efficient adjustment sets for population average causal treatment effect estimation in graphical models*, Journal of Machine Learning Research 21(188):1-86, 2020. Sections 3-4. [https://jmlr.org/papers/v21/19-1026.html](https://jmlr.org/papers/v21/19-1026.html)
