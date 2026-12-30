# Finite-sample bias of ABC adjustment for three summary values

Let $(\theta_i,S_i)$, $1\le i\le n$, be independent copies of $(\theta,S)$, where $n\ge 2$, $\theta$ is real and integrable, and $S$ takes exactly the values $-u,0,v$ with positive probabilities, for $u,v>0$. Write $m(s)=\mathbb E[\theta\mid S=s]$. The observed summary is $0$. Let $w_i=K(|S_i|)$ for a kernel $K$ positive at $0,u,v$, and let $L,C,R$ be the total weights at $-u,0,v$, respectively.

On the event $F$ that at least two distinct summary values occur, let $(\hat a,\hat b)$ minimize $\sum_i w_i(\theta_i-a-b S_i)^2$ over real $a,b$. Define the weighted adjusted mean $T$ and the deviation $d$ of the secant at zero from the conditional mean by

$$
T=\frac{\sum_i w_i(\theta_i-\hat b S_i)}{L+C+R},\qquad
d=\frac{v m(-u)+u m(v)}{u+v}-m(0).
$$

Take $T=0$ off $F$. For every summary vector in $F$ the fit is unique and the conditional bias is

$$
\mathbb E[T\mid S_1,\ldots,S_n]-m(0)
=\frac{(u+v)^2 LR}{C(u^2L+v^2R)+(u+v)^2 LR}\,d.
$$

For every $n\ge 2$, $\mathbb E[T\mid F]-m(0)$ has the sign of $d$, including zero. In particular, for $\theta=|S|$ the adjusted mean is strictly biased upwards given $F$, although the posterior given $S=0$ is concentrated at zero.

## Depends on

- [Normalizing a measure on an event](../../../../Probability/foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Weighted residual sum of squares](../../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/wrss.md)
- [Weighted mean](../../../../Probability/linear-models-multivariate/weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [The closed form minimizes the weighted residual sum of squares](../../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/wrss-wls-closed-form-le.md)
- [Weighted normal equations](../../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/normal-eq-iff-eq-wls-closed-form.md)
- [Least squares and the normal equations](../../supervised-learning/least-squares-ridge-and-lasso-regression/rss-le-iff-normal.md)

## Expansion

A general prerequisite is the conditional bias formula for a weighted least-squares intercept in terms of the secants of the regression function on a finite design.

## Sources

The conditioning, loss and weighted mean conventions are those of the pages under **Depends on**. The finite-sample bias formula and sign criterion are derived here.
