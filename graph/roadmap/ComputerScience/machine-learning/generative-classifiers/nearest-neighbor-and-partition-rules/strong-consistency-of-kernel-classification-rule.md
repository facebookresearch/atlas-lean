# Strong universal consistency of the moving-window kernel classifier

The kernel classification rule with a regular kernel is strongly universally consistent when the bandwidth $h\to0$ and $nh^d\to\infty$, with an exponential deviation bound from a distribution-dependent time on.

**Theorem (strong consistency of the kernel rule).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ have any distribution. Let $K:\mathbb R^d\to[0,\infty)$ be a regular kernel: bounded, with $K\ge b\,\mathbf 1_{S_{0,r}}$ for some $b,r>0$ on the ball $S_{0,r}$, and $\int\sup_{y\in x+S_{0,r}}K(y)\,dx<\infty$. For bandwidth $h=h_n>0$ define

$$
g_n(x)=\mathbf 1\Big\{\sum_{i=1}^n(2Y_i-1)\,K\Big(\frac{x-X_i}{h}\Big)>0\Big\}.
$$

Here $x\in\mathbb R^d$ and $\mathcal D_n=((X_i,Y_i))_{i=1}^n$ consists of the first $n$ terms of an i.i.d. sequence of copies of $(X,Y)$, independent of the test pair $(X,Y)$. The kernel $K$ is understood to be Borel measurable, $S_{0,r}$ is the Euclidean ball of radius $r$ about the origin, and the bandwidths are deterministic.

Write $L_n=\mathbb P(g_n(X)\ne Y\mid\mathcal D_n)$ for the conditional test error and $L^*=\inf_g\mathbb P(g(X)\ne Y)$ for the Bayes error, where $g$ ranges over measurable binary classifiers.

If $h_n\to0$ and $nh_n^d\to\infty$, then there is a constant $c>0$ depending only on $K$ and $d$ such that, for every $\varepsilon>0$, there is $n_0$ depending on $\varepsilon$, on the distribution and on the bandwidth sequence with

$$
\mathbb P(L_n-L^*>\varepsilon)\le2e^{-cn\varepsilon^2}\qquad(n\ge n_0);
$$

in particular $L_n\to L^*$ almost surely for every distribution.

## Expansion

Write $P_X$ for the law of $X$, $\eta(x)=\mathbb P(Y=1\mid X=x)$ and $K_i(x)=K((x-X_i)/h)$. The kernel regression estimate is $\eta_n(x)=\sum_{i=1}^n Y_i K_i(x)/\sum_{i=1}^n K_i(x)$, with estimate and label both $0$ at a zero denominator.

The remaining inputs are a uniform covering bound for kernel weights normalised by the population mass $\mathbb E K_1(x)$, Stone's conditions for weights completed to sum to one, and a bounded-differences majorant of $\int|\eta_n-\eta|\,dP_X$ with vanishing mean.

## Depends on

- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): training and test pairs.
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md): binary decision rule.
- [Optimal measurable classification error](../../pac-learning/bayes-optimal-predictor/optimal-error-measurable-eq-error-binary.md): Bayes error.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): almost sure convergence under the training law.

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md): lower risk bound.
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md): upper risk bound.
- [Finite small-ball derivative almost everywhere](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/finite-small-ball-derivative-almost-everywhere.md): Lebesgue measure relative to $P_X$.
- [Variance of the sample mean of i.i.d. samples](../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md): empirical kernel mass.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): sample and test averages.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrated mass error.
- [Stone's theorem on universal consistency of local averaging rules](stone-universal-consistency-theorem.md): mean regression error.
- [Joint law of a finite independent family](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md): product law of the sample.
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md): concentration of the majorant.
- [Geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): summability of deviation probabilities.
- [First Borel–Cantelli lemma](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): almost sure convergence.

## Sources

- L. Devroye and A. Krzyżak, *An equivalence theorem for L1 convergence of the kernel regression estimate*, Journal of Statistical Planning and Inference 23(1) (1989), main theorem. <https://doi.org/10.1016/0378-3758(89)90040-2>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 10. <https://doi.org/10.1007/978-1-4612-0711-5>
