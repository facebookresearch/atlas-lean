# Stone's theorem on universal consistency of local averaging rules

Local averaging classifiers whose weights satisfy three conditions are consistent for every distribution; in particular k-NN is universally consistent when $k\to\infty$ and $k/n\to0$.

**Theorem (Stone).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ with arbitrary distribution, $\eta(x)=\mathbb P(Y=1\mid X=x)$, and data $(X_1,Y_1),\dots,(X_n,Y_n)$ i.i.d. Let $W_{ni}(x)=W_{ni}(x;X_1,\dots,X_n)\ge0$ with $\sum_iW_{ni}(x)=1$, let $\eta_n(x)=\sum_iW_{ni}(x)Y_i$ and $g_n(x)=\mathbf 1\{\eta_n(x)>1/2\}$. Suppose that for every distribution of $X$:

1. there is $c<\infty$ with $\mathbb E\sum_iW_{ni}(X)f(X_i)\le c\,\mathbb E f(X)$ for all measurable $f\ge0$;
2. for all $a>0$, $\sum_iW_{ni}(X)\mathbf 1\{\|X_i-X\|>a\}\to0$ in probability;
3. $\max_iW_{ni}(X)\to0$ in probability.

Then $\mathbb E\,(\eta_n(X)-\eta(X))^2\to0$, hence $\mathbb E\,L(g_n)\to L^*$, for every distribution of $(X,Y)$. In particular the $k$-nearest neighbor rule (weights $1/k$ on the $k$ nearest points, distance ties broken by index) is universally consistent whenever $k=k_n\to\infty$ and $k_n/n\to0$.

## Expansion

Define local averaging estimators and the three weight conditions. Reduce consistency of $g_n$ to $L^2$ consistency of $\eta_n$ via the plug-in excess-risk bound. Split $\mathbb E(\eta_n-\eta)^2$ into a variance term controlled by condition 3 and a bias term; approximate $\eta$ by a continuous compactly supported function and use conditions 1 and 2. For k-NN, verify condition 1 with Stone's cone-covering lemma ($c$ depends only on $d$) and conditions 2–3 from $k/n\to0$ and $k\to\infty$.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)

## Sources

- C. J. Stone, *Consistent nonparametric regression*, Annals of Statistics 5(4) (1977), main theorem and nearest neighbor corollaries. <https://doi.org/10.1214/aos/1176343886>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 6. <https://doi.org/10.1007/978-1-4612-0711-5>
