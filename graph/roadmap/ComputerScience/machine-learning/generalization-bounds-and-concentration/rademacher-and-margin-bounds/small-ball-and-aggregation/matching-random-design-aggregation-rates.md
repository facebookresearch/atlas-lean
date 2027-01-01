# Matching aggregation rates in random-design Gaussian regression

For integers $n\ge 1$ and $M\ge 2$, take $n$ independent copies of $(X,Y)$, where $X$ has law $P_X$ and $Y=f(X)+\xi$ with $\xi\sim\mathcal N(0,\sigma^2)$ independent of $X$, $\sigma>0$. For a dictionary of $M$ predictors, when do upper and lower bounds match for expected squared $L^2(P_X)$ error minus the best squared error over the dictionary, its convex hull or its full linear span?

For each comparison, distinguish a unit $L^2(P_X)$ bound on the predictors from a uniform $L^\infty(P_X)$ bound. Specify the class of regression functions, what is known about $P_X$, the admissible range of $M$ as a function of $n$, any minimum sample size and the dependence of the constants.

## Depends on

- [Model-selection, convex, and linear aggregation problems](statistical-aggregation-problems.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Gaussian upper bound for model selection by mirror averaging](gaussian-mirror-averaging-upper-bound.md)
- [Local packing lower bound for Gaussian regression](local-packing-gaussian-regression-lower-bound.md)
- [Gaussian lower bound for sparse and full linear aggregation](orthonormal-sparse-aggregation-lower-bound.md)
- [Linear aggregation upper bound with a known Gram matrix](known-gram-linear-aggregation-upper-bound.md)

## Expansion

1. Match the mirror-averaging upper bound with a lower bound of order $(\log M)/n$ for arbitrary estimators, not just selectors.
2. Establish the convex lower bound by a packing in the probability simplex and the upper bound by sparse mixtures, testing $M/n$ for $M\le\sqrt n$ and $\sqrt{\log(1+M/\sqrt n)/n}$ for $M>\sqrt n$.
3. For $M\le n$, match the linear bounds on a common bounded class and determine which design assumptions give an $M/n$ bound for ordinary empirical least squares instead of projection with a known Gram matrix.
4. Prove the sparse and full linear lower bound with an absolute constant also for $2\le M\le 9$. For $k=1$ and these $M$, the local entropy bound $\tfrac12\log(2(M-1))$ in the cited packing argument is at most $2\log 2$, below what the local packing lemma requires.

## Sources

- A. B. Tsybakov, [*Discussion of “2004 IMS Medallion Lecture: Local Rademacher complexities and oracle inequalities in risk minimization” by V. Koltchinskii*](https://arxiv.org/pdf/0708.0124v1), Annals of Statistics 34 (2006), electronic reprint, pp. 1–2, (1) (minimax comparison and the model-selection and convex targets).
- A. B. Tsybakov, [*Optimal rates of aggregation*](https://doi.org/10.1007/978-3-540-45167-9_23), Learning Theory and Kernel Machines, COLT 2003, LNCS 2777, pp. 303–313, Theorem 1 (not read; unverified).
- P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*, Statistical Science 27 (2012), [electronic reprint, arXiv:1108.5116v2](https://arxiv.org/pdf/1108.5116v2), §1, (1.1), Theorem 2.1 and §3, (3.4) (fixed-design comparison only).
- P. Rigollet and A. B. Tsybakov, [*Sparse estimation by exponential weighting*](https://doi.org/10.1214/12-STS393), Statistical Science 27(4) (2012), pp. 558–575, print edition, Theorem 2.1 and §3 (not read; unverified).
- J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, [*Distribution-free robust linear regression*](https://content.ems.press/assets/public/full-texts/serials/msl/4/3/4180360/online/10.4171-msl-27.pdf), Mathematical Statistics and Learning 4 (2021), §2, (2.2)–(2.5), pp. 263–264 (population projection versus empirical least squares).
