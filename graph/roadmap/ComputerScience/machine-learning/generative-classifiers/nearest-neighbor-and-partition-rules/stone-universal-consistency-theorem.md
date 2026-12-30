# Stone's theorem on universal consistency of local averaging rules

Local averaging classifiers whose weights satisfy three conditions are consistent for every distribution; in particular k-NN is universally consistent when $k\to\infty$ and $k/n\to0$.

**Theorem (Stone).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ with arbitrary distribution, $\eta(x)=\mathbb P(Y=1\mid X=x)$, and data $(X_1,Y_1),\dots,(X_n,Y_n)$ i.i.d. Let $W_{ni}(x)=W_{ni}(x;X_1,\dots,X_n)\ge0$ with $\sum_iW_{ni}(x)=1$, let $\eta_n(x)=\sum_iW_{ni}(x)Y_i$ and $g_n(x)=\mathbf 1\{\eta_n(x)>1/2\}$. Suppose that for every distribution of $X$:

1. there is $c<\infty$ with $\mathbb E\sum_iW_{ni}(X)f(X_i)\le c\,\mathbb E f(X)$ for all measurable $f\ge0$;
2. for all $a>0$, $\sum_iW_{ni}(X)\mathbf 1\{\|X_i-X\|>a\}\to0$ in probability;
3. $\max_iW_{ni}(X)\to0$ in probability.

Then $\mathbb E\,(\eta_n(X)-\eta(X))^2\to0$, hence $\mathbb E\,L(g_n)\to L^*$, for every distribution of $(X,Y)$. In particular the $k$-nearest neighbor rule (weights $1/k$ on the $k$ nearest points, distance ties broken by index) is universally consistent whenever $k=k_n\to\infty$ and $k_n/n\to0$.

## Expansion

Stone's cone-covering lemma: for any indexed sample $x_0,\ldots,x_n\in\mathbb R^d$ and $1\le k\le n$, each index $i$ is among the $k$ nearest neighbors of at most $C_d k$ indices $j$ with $x_j\ne x_i$. Each query excludes its own index, distance ties are broken by index, and $C_d$ depends only on $d$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Nearest Neighbor Index](../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)
- [Measurable kernel True Prob](../../pac-learning/bayes-optimal-predictor/measurable-kernel-true-prob.md)
- [Joint law of a finite independent family of random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [The risk of the 0-1 loss is the 0-1 error](../../pac-learning/risk-of-the-0-1-loss/risk-zero-one-loss-eq-to-real-error.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Variance of a zero–one random variable](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/variance-of-a-zero-one-random-variable/variance-of-a-zero-one-random-variable.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)
- [L² weak law of large numbers](../../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)

## Sources

- C. J. Stone, *Consistent nonparametric regression*, Annals of Statistics 5(4) (1977), main theorem and nearest neighbor corollaries. <https://doi.org/10.1214/aos/1176343886>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 6. <https://doi.org/10.1007/978-1-4612-0711-5>
