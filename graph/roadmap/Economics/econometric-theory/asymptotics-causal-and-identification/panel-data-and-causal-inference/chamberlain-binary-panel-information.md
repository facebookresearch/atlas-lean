# Chamberlain logistic necessity for root-n binary panel estimation

Chamberlain showed that in the two-period fixed-effects binary response panel with bounded regressors, the semiparametric information for the slope is zero unless the error distribution is logistic, so regular root-n estimation is possible only in the conditional logit case.

**Setting.** Periods $t=1,2$; $\Pr(y_{it}=1\mid x_i,\alpha_i)=F(x_{it}'\beta+\alpha_i)$ with $y_{i1},y_{i2}$ independent given $(x_i,\alpha_i)$; $F$ is a known continuous, strictly increasing CDF with a continuous positive density; the law of $\alpha_i$ given $x_i$ is unrestricted; $x_i=(x_{i1},x_{i2})$ is strictly exogenous with bounded support, and $\Delta x_i=x_{i2}-x_{i1}$ is not concentrated on a proper linear subspace.

**Theorem (Chamberlain 2010).** If the semiparametric information bound for $\beta$ is positive, then $F$ is logistic up to location and scale:

$$
F(v)=\Lambda(a+bv)\quad\text{for some } a\in\mathbb{R},\ b>0,\qquad \Lambda(v)=\frac{e^v}{1+e^v}.
$$

Hence for any non-logistic $F$ the information is zero and no regular $\sqrt N$-consistent estimator of $\beta$ exists, even where $\beta$ is identified; in the logistic case the conditional MLE attains a positive bound.

## Expansion

- Characterize the information bound as the minimal distance of the $\beta$-score from the closed span of scores of the unrestricted effect distribution.
- Show positivity requires a function of $(y_{i1},y_{i2},x_i)$ orthogonal to all mixtures over $\alpha$, using bounded support of $x_i$.
- Show such a function exists only if the odds ratio of $F$ is multiplicatively separable, which forces the logistic form.

## Depends on

- [Chamberlain conditional logit for fixed-effects binary panels](chamberlain-conditional-logit-panel.md)

## Proof depends on

- [Chamberlain zero information in binary response](../nonparametric-and-semiparametric-theory/chamberlain-zero-information-binary.md)

## Sources

- [G. Chamberlain, Binary Response Models for Panel Data: Identification and Information, Econometrica 78 (2010), 159-168](https://doi.org/10.3982/ecta8419)
