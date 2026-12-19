# Error, rejection and risk in selective classification

Let $(X,Y)$ have a probability law on $\mathcal X\times\{1,\ldots,K\}$, where $\mathcal X$ is a measurable space and $K\ge 1$ is an integer. Give finite label and decision sets the discrete σ-algebra.

A selective classifier consists of two measurable maps: a label $h:\mathcal X\to\{1,\ldots,K\}$ and a rejection indicator $r:\mathcal X\to\{0,1\}$. It reports $h(x)$ when $r(x)=0$ and abstains when $r(x)=1$. Its error and rejection probabilities are

$$
E(h,r)=\mathbb P(h(X)\ne Y,\ r(X)=0),\qquad R(r)=\mathbb P(r(X)=1).
$$

The error probability counts wrong predictions under the original law, not under the law conditional on acceptance. For $0\le c<1$, the penalized risk is

$$
L_c(h,r)=(1-c)E(h,r)+cR(r).
$$

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [The 0-1 loss](../../supervised-learning/bayes-classifier/zero-one-loss.md)

## Proof depends on

None.

## Sources

- H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §2, pp. 2–3, (1) for the two decisions and probabilities; §3.1, p. 4, (4) with $c_{\mathrm{out}}=0$ and $c=c_{\mathrm{in}}<1$ for the risk.
- Original reject cost formulation: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
