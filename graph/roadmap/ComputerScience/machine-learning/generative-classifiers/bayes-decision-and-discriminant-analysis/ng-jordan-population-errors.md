# Population naive Bayes error is at least the best affine threshold error

Let $(X,Y)$ have a joint law on $\mathcal X\times\{T,F\}$, where $\mathcal X=\{0,1\}^n$ or $\mathcal X=[0,1]^n$ with $n\ge 1$, and write $\epsilon(h)=\Pr(h(X)\ne Y)$ for a rule $h:\mathcal X\to\{T,F\}$. Take the population naive Bayes parameters of this law and assume $0<\pi_T<1$, together with $0<q_{ib}<1$ for every coordinate $i$ and label $b$ when $\mathcal X=\{0,1\}^n$, or $\sigma_i^2>0$ for every $i$ when $\mathcal X=[0,1]^n$. Let $h_{\mathrm{Gen},\infty}$ be the naive Bayes rule with these parameters, which returns $T$ exactly when $L_\infty(x)>0$, and let $\mathcal H$ be the class of rules on $\mathcal X$ that return $T$ exactly when $\beta^\top x+\theta>0$, for $\beta\in\mathbb R^n$ and $\theta\in\mathbb R$. Then $h_{\mathrm{Gen},\infty}$ belongs to $\mathcal H$, so

$$
\inf_{h\in\mathcal H}\epsilon(h)\le\epsilon(h_{\mathrm{Gen},\infty}).
$$

This is Proposition 1 of Ng and Jordan for the naive Bayes pair, with the error of the population discriminative rule read as the infimum over $\mathcal H$.

## Depends on

- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Generative and discriminative fitting criteria](ng-jordan-fitting-criteria.md)
- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Log joint odds of Bernoulli naive Bayes are affine](../naive-bayes-classifiers/log-joint-sub.md)
- [Comparing joint densities compares the discriminants](../gaussian-discriminant-analysis/joint-le-joint-iff.md)

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §2, PDF pp. 2 and 3, the continuous-input paragraph and the discriminative analog; §3, PDF p. 3, opening paragraph (both rules are linear classifiers), Proposition 1, footnote 1 and the paragraph explaining Proposition 1.
