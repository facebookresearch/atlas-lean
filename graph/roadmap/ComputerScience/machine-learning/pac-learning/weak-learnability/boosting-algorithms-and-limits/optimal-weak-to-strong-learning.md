# Optimal weak-to-strong learning

Larsen and Ritzert gave a weak-to-strong learning algorithm with optimal sample complexity in terms of the base class VC dimension, the advantage gamma, the accuracy and the confidence, together with a matching lower bound in a range of gamma.

**Theorem (Larsen–Ritzert, 2022).** Let $\mathcal{H}$ be a base class of VC dimension $d \ge 1$, and let a $\gamma$-weak learner for a concept $c$ return, on every distribution over a sample, a hypothesis from $\mathcal{H}$ with error at most $1/2 - \gamma$.

1. (Upper bound) There is an algorithm that, using a $\gamma$-weak learner, outputs with probability at least $1 - \delta$ over $m$ i.i.d. labeled examples a classifier with error at most $\varepsilon$, whenever

$$
m \ge C\left(\frac{d}{\gamma^2\varepsilon} + \frac{1}{\varepsilon}\ln\frac1\delta\right)
$$

for an absolute constant $C$.
2. (Lower bound) For all $\gamma, \delta$ with $2^{-d} < \gamma < 1/80$ and $\delta < 1/3$, and all sufficiently small $\varepsilon$, there are a concept class and a base class $\mathcal{H}$ of VC dimension at most $d$ such that every algorithm using a $\gamma$-weak learner for this class needs $\Omega\bigl(\frac{d}{\gamma^2\varepsilon} + \frac1\varepsilon\ln\frac1\delta\bigr)$ samples to reach error $\varepsilon$ with probability $1 - \delta$.

## Expansion

The algorithm runs AdaBoost (or another margin-maximizing booster) on many overlapping subsamples obtained by Hanneke's recursive splitting of the sample, each producing a voting classifier with margin $\Omega(\gamma)$ on its subsample, and outputs the majority vote over all of them. A margin-based generalization bound for voting classifiers of base VC dimension $d$ with margin $\gamma$ gives error $O(d/(\gamma^2 m))$ up to logarithms for each run, and Hanneke's analysis of the recursive splitting removes the logarithmic factors. The lower bound constructs a concept class where the weak learner reveals little information per base hypothesis, combining a shattered-set argument with a margin construction valid only for $\gamma$ in the stated range.

Key unstated prerequisites needed before this node is ready for formalization:

- Margin-based generalization bounds for majority votes of a base class of finite VC dimension.
- Hanneke's recursive sample-splitting scheme for optimal PAC learning.
- Lower-bound constructions for weak-to-strong learning in the regime $2^{-d} < \gamma < 1/80$.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)
- [Optimal sample complexity of realizable PAC learning](../../optimal-sample-complexity-of-realizable-pac-learning.md)

## Sources

- K. G. Larsen and M. Ritzert, "Optimal weak to strong learning", Advances in Neural Information Processing Systems 35 (2022), [doi:10.52202/068431-2379](https://doi.org/10.52202/068431-2379) (Theorem 1 for the upper bound and Theorem 2 for the lower bound).
