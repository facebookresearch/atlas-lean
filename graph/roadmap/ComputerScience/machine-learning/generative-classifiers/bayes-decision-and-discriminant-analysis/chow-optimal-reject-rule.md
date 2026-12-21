# Chow's optimal reject rule and error-reject tradeoff

With a rejection cost $d<1/2$, Chow's rule, which predicts the most probable class or abstains when its posterior is below $1-d$, minimizes the expected cost.

**Theorem (Chow's optimal reject rule).** Let $(X,Y)\in\mathcal X\times\{1,\dots,K\}$ with posteriors $p_k(x)=\mathbb P(Y=k\mid X=x)$, and let a classifier with reject option be a measurable map $h:\mathcal X\to\{1,\dots,K,\mathrm{r}\}$ with cost $1$ for an error, $0$ for a correct decision and $d\in[0,1-1/K]$ for rejection $\mathrm r$. Then the expected cost $\mathbb E\,c(h(X),Y)$ is minimized by

$$
h^*(x)=\begin{cases}\arg\max_k p_k(x) & \text{if } \max_k p_k(x)\ge 1-d,\\ \mathrm r & \text{otherwise,}\end{cases}
$$

with ties in the $\arg\max$ broken by any fixed rule. Moreover, for the family of rules $h_t$ with threshold $1-t$, the error rate $E(t)$ and reject rate $R(t)$ satisfy $E(t)=-\int_0^{t}s\,dR(s)$, so the error–reject curve is monotone and is determined by the reject curve.

## Expansion

Write the conditional cost of each action given $X=x$: predicting $k$ costs $1-p_k(x)$, rejecting costs $d$. Minimize pointwise and measurably select the minimizer. For the tradeoff, express $E(t)$ and $R(t)$ through the distribution of $M(X)=\max_kp_k(X)$ and integrate by parts.

## Depends on

- [The Bayes classifier is optimal](../../supervised-learning/bayes-classifier/is-bayes-estimator.md)

## Proof depends on

- [The Bayes classifier is optimal](../../supervised-learning/bayes-classifier/is-bayes-estimator.md)

## Sources

- C. K. Chow, *On optimum recognition error and reject tradeoff*, IEEE Transactions on Information Theory 16(1) (1970), Sections II–III. <https://doi.org/10.1109/TIT.1970.1054406>
