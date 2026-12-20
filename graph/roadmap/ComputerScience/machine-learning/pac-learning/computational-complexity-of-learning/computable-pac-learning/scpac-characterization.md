# Characterization of proper SCPAC learnability

For a class $\mathcal H$ of total computable functions $\mathbb N\to\{0,1\}$, the following are equivalent:

1. $\mathcal H$ is properly and agnostically SCPAC learnable: both the learner with outputs in $\mathcal H$ and its sample size bound are computable.
2. $\mathcal H$ has finite VC dimension and admits a computable implementation of empirical risk minimization for 0-1 loss.

Finite VC dimension means that the sizes of finite sets on which $\mathcal H$ realizes every binary labeling are bounded. No effective enumeration of $\mathcal H$ is assumed.

## Depends on

- [SCPAC learnability](scpac-learnability.md)
- [Realizing every trace is shattering](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family-eq-univ-iff.md)
- [Computable empirical risk minimization](computable-erm.md)

## Proof depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)
- [Sauer-Shelah bound on traces](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/card-trace-family-le-sum-vc-dim.md)
- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](../../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, Definitions 2 and 3; §2.2, Definition 6 and Proposition 7; §3.1, Theorem 8.
