# Audibert-Tsybakov fast rates for plug-in classifiers under the margin condition

Under Hölder smoothness of the regression function and Tsybakov's margin condition, local polynomial plug-in classifiers attain minimax rates, which are faster than $1/n$ in the upper bound when $\alpha\beta>\beta+d$.

**Theorem (Audibert–Tsybakov).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ with $\eta(x)=\mathbb P(Y=1\mid X=x)$. Assume (i) $\eta$ is $\beta$-Hölder with constant $L$ for some $\beta>0$; (ii) the marginal $P_X$ has a density bounded above and below by positive constants on a compact $(c_0,r_0)$-regular support (strong density assumption); (iii) the margin condition $P_X(0<|\eta(X)-1/2|\le t)\le C_0t^{\alpha}$ for all $t>0$, with $\alpha\ge0$. For i.i.d. samples of size $n$, a plug-in classifier $\hat g_n=\mathbf 1\{\hat\eta_n>1/2\}$ built from a local polynomial estimator of degree $\lfloor\beta\rfloor$ with bandwidth of order $n^{-1/(2\beta+d)}$ satisfies, uniformly over the class,

$$
\mathbb E\,L(\hat g_n)-L^*\le C\,n^{-\beta(1+\alpha)/(2\beta+d)}.
$$

Separately, in the regime $\alpha\beta\le d$, no classifier attains a faster rate uniformly over the class: $\inf_{g_n}\sup\big(\mathbb E L(g_n)-L^*\big)\ge c\,n^{-\beta(1+\alpha)/(2\beta+d)}$. The upper-bound exponent $\beta(1+\alpha)/(2\beta+d)$ exceeds $1/2$ iff $\alpha\beta>d/2$, and exceeds $1$ iff $\alpha\beta>\beta+d$; the latter is outside the regime $\alpha\beta\le d$ of the lower bound, so rates faster than $1/n$ appear only as upper bounds, for classes in which $\eta$ rarely approaches $1/2$ on the support.

## Expansion


The strong density assumption and the underlying local polynomial fit are defined, and the dyadic argument shows how pointwise regression tails yield an excess-risk bound under the margin condition. What remains is to specify the Hölder class and the clipped, eigenvalue-screened estimator, prove its pointwise exponential deviation bound (Theorem 3.2 and Section 6.1), and give the Assouad construction for the strong-density lower bound when $\alpha\beta\le d$ (Theorem 3.5 and Section 6.2).

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Bernstein class condition for fast excess-risk rates](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)
- [Strong density assumption for classification](strong-density-assumption-for-classification.md)
- [Local polynomial regression estimator](local-polynomial-regression-estimator.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Bernstein class condition for fast excess-risk rates](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md)
- [Binary excess risk as weighted disagreement](binary-excess-risk-identity.md)
- [Disagreement at the binary classification threshold](binary-threshold-disagreement.md)
- [Strong density assumption for classification](strong-density-assumption-for-classification.md)
- [Local polynomial regression estimator](local-polynomial-regression-estimator.md)
- [Plug-in risk bound from pointwise regression tails](plug-in-risk-bound-from-pointwise-regression-tails.md)

## Sources

- J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in classifiers*, Annals of Statistics 35(2) (2007), Section 3 (plug-in upper bounds) and Section 4 (minimax lower bounds). <https://doi.org/10.1214/009053606000001217>
