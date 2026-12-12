# Auditing rich subgroup fairness is equivalent to weak agnostic learning

For a class of subgroups, auditing a classifier for unfairness on some subgroup is computationally equivalent to weak agnostic learning of that class, and a no-regret game between learner and auditor computes the optimal fair classifier.

Let $(X, Y)$ have a joint law with $Y \in \{0,1\}$, $\mathcal{H}$ a class of classifiers and $\mathcal{G}$ a class of group indicators $g : X \to \{0,1\}$, both of finite VC dimension. For a randomized classifier $D$ define the statistical parity violation $\alpha_{\mathrm{SP}}(g, D) = |\Pr(D(X) = 1, g(X) = 1) - \Pr(D(X) = 1)\Pr(g(X) = 1)|$, which is zero when $\Pr(g = 1) = 0$, and similarly, assuming $\Pr(Y = 0) > 0$, the false-positive violation $\alpha_{\mathrm{FP}}(g, D) = |\Pr(D = 1, g = 1 \mid Y = 0) - \Pr(D = 1 \mid Y = 0)\Pr(g = 1 \mid Y = 0)|$. $D$ is $\gamma$-fair with respect to $\mathcal{G}$ if $\alpha(g, D) \le \gamma$ for every $g \in \mathcal{G}$.

**Theorem (Kearns-Neel-Roth-Wu).** (i) Auditing: deciding whether a given classifier is $\gamma$-fair with respect to $\mathcal{G}$ is computationally equivalent to weak agnostic learning of $\mathcal{G}$, with polynomial losses in the accuracy parameters in both directions as quantified in the source; in particular auditing is hard in the worst case even for simple classes. (ii) Learning: assume feasibility, that some randomized classifier over $\mathcal{H}$ is $\gamma$-fair, and let $\mathrm{OPT}$ be the least error among such classifiers. Given cost-sensitive classification oracles for $\mathcal{H}$ and $\mathcal{G}$, the source's no-regret dynamics output, for every $\varepsilon > 0$, a randomized classifier with error at most $\mathrm{OPT} + \varepsilon$ and violation at most $\gamma + \varepsilon$ for every $g \in \mathcal{G}$, using a number of oracle calls and samples polynomial in $1/\varepsilon$ and the VC dimensions.

## Expansion

Auditing for statistical parity on group $g$ amounts to finding $g$ correlating with the classifier's predictions, which is an agnostic learning problem with labels given by predictions; conversely an auditor yields a weak agnostic learner by auditing a classifier equal to the labels. For learning, the fair empirical risk minimization problem is a linear program over randomized classifiers whose Lagrangian is a zero-sum game; no-regret dynamics with oracle best responses converge to an approximate equilibrium, which corresponds to an approximately optimal fair classifier. A good expansion adds pages for subgroup fairness constraints, the auditing reduction and the Lagrangian game.

## Depends on

- [Group fairness criteria for scores and classifiers](../../algorithmic-fairness/group-fairness-criteria-for-scores-and-classifiers.md)
- [Multiaccurate predictors](../multiaccurate-predictor.md)

## Proof depends on

- [Von Neumann's minimax theorem from coupled multiplicative-weights self-play](../../online-learning-and-boosting/games-approachability-and-calibration/minimax-theorem-via-no-regret-dynamics.md)
- [Multiplicative weights against best responses solves zero-sum games to accuracy epsilon](../../online-learning-and-boosting/games-approachability-and-calibration/multiplicative-weights-solves-zero-sum-games.md)
- [Multicalibration is efficiently reducible to weak agnostic learning of the group class](../multicalibration-from-weak-agnostic-learning.md)

## Sources

- Michael Kearns, Seth Neel, Aaron Roth, Zhiwei Steven Wu, *Preventing fairness gerrymandering: auditing and learning for subgroup fairness*, Proceedings of the 35th International Conference on Machine Learning, PMLR 80 (2018), Theorems 2.11 and 4.1 and Section 4 (auditing equivalence and learning subgroup-fair classifiers). [https://proceedings.mlr.press/v80/kearns18a.html](https://proceedings.mlr.press/v80/kearns18a.html)
