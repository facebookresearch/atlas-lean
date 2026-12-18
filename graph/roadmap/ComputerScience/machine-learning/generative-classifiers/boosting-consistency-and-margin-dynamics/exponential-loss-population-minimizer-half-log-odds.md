# AdaBoost minimizes exponential loss whose population minimizer is half the log-odds

The population minimizer of the exponential loss is half the log-odds, so AdaBoost estimates the same target as additive logistic regression.

**Theorem (Friedman–Hastie–Tibshirani).** Let $(X,Y)\in\mathcal X\times\{-1,1\}$ with $\eta(x)=\mathbb P(Y=1\mid X=x)\in(0,1)$ for $P_X$-a.e. $x$. Then the minimizer over measurable $F:\mathcal X\to\mathbb R$ of $\mathbb E\,e^{-YF(X)}$ is

$$
F^*(x)=\frac12\log\frac{\eta(x)}{1-\eta(x)},\qquad\text{equivalently}\qquad\eta(x)=\frac{1}{1+e^{-2F^*(x)}},
$$

unique up to $P_X$-null sets, and the binomial log-likelihood loss $\log(1+e^{-2YF(X)})$ has the same population minimizer. Moreover, discrete AdaBoost is a stagewise fitting of an additive model $F=\sum_mc_mf_m$ that, at each step, chooses the base classifier $f_m$ and coefficient $c_m$ minimizing the empirical exponential loss of $F_{m-1}+cf$; the AdaBoost weights are proportional to $e^{-Y_iF_{m-1}(X_i)}$ and $c_m=\frac12\log\frac{1-\operatorname{err}_m}{\operatorname{err}_m}$ for weighted error $\operatorname{err}_m\in(0,1)$.

## Expansion

Minimize the conditional exponential risk $\eta e^{-F}+(1-\eta)e^{F}$ pointwise in $F$ and justify measurable selection. Compare with the conditional log-likelihood to show the minimizers coincide. For the stagewise interpretation, expand the empirical exponential loss of $F_{m-1}+cf$, identify the weights, minimize over $f\in\{\pm1\}$-valued classifiers by weighted error and over $c$ in closed form.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [AdaBoost is greedy coordinate descent on the exponential loss](../../online-learning-and-boosting/adaboost/exp-loss-score-succ-le.md)

## Sources

- J. Friedman, T. Hastie and R. Tibshirani, *Additive logistic regression: a statistical view of boosting*, Annals of Statistics 28(2) (2000), Section 3 (exponential criterion and its population minimizer) and Section 4. <https://doi.org/10.1214/aos/1016218223>
