# Generative and discriminative fitting criteria

For a common parametric family of joint laws of inputs and labels, a **generative-discriminative pair** uses a joint likelihood maximizer for the generative fit. The discriminative fit either maximizes the conditional likelihood of the labels given the inputs or minimizes the number of training errors after thresholding the conditional probabilities.

In the binary comparison of Ng and Jordan, the discriminative class $\mathcal H$ consists of rules on $\{0,1\}^n$ or $[0,1]^n$ with $n\ge 1$ that return $T$ exactly when $\beta^\top x+\theta>0$, and $F$ otherwise, for $\beta\in\mathbb R^n$, $\theta\in\mathbb R$. Logistic regression assigns $T$ probability $1/(1+\exp(-\beta^\top x-\theta))$.

For the formal error comparison, $h_{\mathrm{Dis}}$ minimizes empirical 0-1 risk over $\mathcal H$ on the nonempty sample. This criterion is distinct from minimizing logistic negative log-likelihood.

## Depends on

- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Conditional likelihood of the logistic model](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/logistic-and-softmax-regression/likelihood.md)
- [Negative log-likelihood of logistic regression](../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)

## Proof depends on

None.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §1, PDF pp. 1 and 2, definition of the pair; §2, PDF pp. 2 and 3, equation (3) and the two objectives.
