# Dorn-Guo: sharp bounds under Tan's marginal sensitivity model

Under Tan's marginal sensitivity model, the sharp bounds on a mean potential outcome are attained by weights that switch at an explicit conditional quantile of the outcome among the treated.

**Theorem (Dorn–Guo).** Let $(X,A,Y)$ be observed with binary $A$, propensity $e(x)=P(A=1\mid X=x)\in(0,1)$, and potential outcome $Y(1)$ with $Y=Y(1)$ when $A=1$, and assume $\mathbb E\big[\mathbb E[|Y|\mid X,A=1]\big]<\infty$; since the model's odds tilts are bounded by $\Lambda$, every full-data law in the model then has $\mathbb E|Y(1)|<\infty$. For $\Lambda\ge1$, the marginal sensitivity model allows any full-data law in which $\Lambda^{-1}\le\frac{P(A=1\mid X,Y(1))/P(A=0\mid X,Y(1))}{e(X)/(1-e(X))}\le\Lambda$ almost surely. Let $\tau=\Lambda/(1+\Lambda)$ and $q_\tau(x)$ the $\tau$-quantile of $Y$ given $X=x,A=1$ (with continuous conditional laws). Then the sharp upper bound on $\mathbb E[Y(1)]$ over the model is

$$
\mathbb E\Big[AY+(1-A)\,\frac{\mathbb E\big[Y\,w^+(X,Y)\mid X,A=1\big]}{\mathbb E\big[w^+(X,Y)\mid X,A=1\big]}\Big],\qquad w^+(x,y)=\Lambda\,\mathbf 1\{y>q_\tau(x)\}+\Lambda^{-1}\mathbf 1\{y\le q_\tau(x)\},
$$

and the sharp lower bound is obtained with $q_{1-\tau}$ and the roles of $\Lambda,\Lambda^{-1}$ exchanged. At $\Lambda=1$ both reduce to the inverse-propensity-weighted mean.

## Expansion

The unobserved mean of $Y(1)$ among the untreated is the treated conditional law reweighted, by Bayes' rule, by the reciprocal of the ratio of treatment odds in the definition of the model, which again lies in $[\Lambda^{-1},\Lambda]$; maximizing a linear functional over such weights with a normalization constraint is a fractional knapsack problem whose solution is a threshold at a quantile. A good expansion adds pages for the marginal sensitivity model, the reweighting representation of the missing mean, and the quantile-threshold optimizer.

## Depends on

- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)
- [The propensity score is a balancing score](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete-propensity.md)
- [Rosenbaum's sensitivity bounds for matched-pair signed score tests with general scores](../../../../Probability/nonparametric-survival/sensitivity-analysis-for-unmeasured-confounding/rosenbaums-sensitivity-bounds-for-matched-pair-tests.md)

## Proof depends on

- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)
- [The propensity score is a balancing score](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete-propensity.md)

## Sources

- J. Dorn, K. Guo, *Sharp sensitivity analysis for inverse propensity weighting via quantile balancing*, Journal of the American Statistical Association 118(544):2645-2657, 2023. Theorem 1 (sharp bounds). <https://doi.org/10.1080/01621459.2022.2069572>
- Z. Tan, *A distributional approach for causal inference using propensity scores*, Journal of the American Statistical Association 101(476):1619-1637, 2006. Section 4 (the marginal sensitivity model). <https://doi.org/10.1198/016214506000000023>
