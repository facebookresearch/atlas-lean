# Weak-learning oracle over a base class

Let $X$ be a domain, and let $\mathcal{H}$ and $B$ be classes of functions $X \to \{\pm 1\}$: the target class and the base class. Fix an edge $\gamma \in (0, 1/2)$ and a failure probability $\delta_0 \in [0, 1)$.

A training set $S = ((x_1, y_1), \dots, (x_m, y_m))$ of $m \ge 1$ labeled examples is *labeled by* $\mathcal{H}$ if some $h^\star \in \mathcal{H}$ has $y_i = h^\star(x_i)$ for every $i$. A probability vector on $S$ is a vector $D \in \mathbb{R}^m$ with $D_i \ge 0$ for every $i$ and $\sum_i D_i = 1$, and the weighted error of a function $h : X \to \{\pm 1\}$ under $D$ is

$$
L_D(h) = \sum_{i=1}^{m} D_i \, \mathbf{1}[h(x_i) \ne y_i].
$$

A *$\gamma$-weak-learning oracle for $\mathcal{H}$ over $B$ with failure probability $\delta_0$* is a randomized procedure $\mathrm{WL}$ that, given any training set $S$ labeled by $\mathcal{H}$ and any probability vector $D$ on $S$, returns a hypothesis $\mathrm{WL}(D, S) \in B$ such that, with probability at least $1 - \delta_0$ over its internal randomness,

$$
L_D(\mathrm{WL}(D, S)) \le \tfrac{1}{2} - \gamma.
$$

## Remarks

The source's claims beyond the statement above. "One possible approach is to take a “simple” hypothesis class, denoted $B$, and to apply ERM with respect to $B$ as the weak learning algorithm. For this to work, we need that $B$ will satisfy two requirements: • $\mathrm{ERM}_B$ is efficiently implementable. • For every sample that is labeled by some hypothesis from $\mathcal{H}$, any $\mathrm{ERM}_B$ hypothesis will have an error of at most $1/2 - \gamma$." (Section 10.1, p. 132).

## Depends on

- [Weighted training error](../online-learning-and-boosting/adaboost/err.md)

## Proof depends on

None.

## Background

- [The weak-learning assumption](../online-learning-and-boosting/adaboost/weak-learner.md): the deterministic form used in the analysis of AdaBoost's training error, which covers only weightings with every $D_i > 0$ but asks the weighted error to be positive.
- [Weak PAC learnability](../pac-learning/weak-learnability/is-weak-paclearnable.md): the distributional notion, accuracy slightly better than random guessing on i.i.d. examples from every realizable distribution.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Section 10.1 (empirical risk minimization over a base class $B$ as the weak learner, under the requirement that every sample labeled by a hypothesis of $\mathcal{H}$ has an empirical risk minimizer of error at most $1/2 - \gamma$), Section 10.1.1 (minimizing the weighted risk $L_D$ for a probability vector $D$ over the sample, which AdaBoost requires), Section 10.2 (the weak learner $\mathrm{WL}(D^{(t)}, S)$ called in each round, which may fail with probability at most $\delta$) and Remark 10.2. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
