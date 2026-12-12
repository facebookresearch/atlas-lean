# Sequential Rademacher complexity characterizes online learnability

Rakhlin, Sridharan and Tewari characterized the minimax regret of online supervised learning with absolute loss by the sequential Rademacher complexity of the class, defined through trees.

**Theorem (Rakhlin–Sridharan–Tewari, 2015).** Let $\mathcal{F}$ be a class of functions $X \to [-1, 1]$ and consider the following $T$-round game, $T \ge 1$: at round $t$ the adversary reveals $x_t \in X$; the learner then chooses a (possibly randomized) prediction $\hat y_t \in [-1, 1]$; the adversary then reveals $y_t \in [-1, 1]$, possibly depending on all previous rounds but not on the learner's current randomness; the learner suffers $|\hat y_t - y_t|$. Let $\mathcal{V}_T$ be the minimax value of the normalized expected regret $\frac1T\bigl(\sum_t |\hat y_t - y_t| - \inf_{f \in \mathcal{F}}\sum_t |f(x_t) - y_t|\bigr)$. The sequential Rademacher complexity is

$$
\mathfrak{R}_T(\mathcal{F}) = \sup_{\mathbf{x}} \mathbb{E}_\epsilon \sup_{f \in \mathcal{F}} \frac1T\sum_{t=1}^T \epsilon_t f(\mathbf{x}_t(\epsilon_{1:t-1})),
$$

the supremum over complete binary trees $\mathbf{x}$ of depth $T$ labeled by elements of $X$ and $\epsilon_1, \ldots, \epsilon_T$ independent uniform signs. Under the measurability conditions of the source (for example $X$ countable), $\frac12\mathfrak{R}_T(\mathcal{F}) \le \mathcal{V}_T \le 2\,\mathfrak{R}_T(\mathcal{F})$; in particular $\mathcal{F}$ is online learnable (with $\mathcal{V}_T \to 0$) if and only if $\mathfrak{R}_T(\mathcal{F}) \to 0$.

## Expansion

The upper bound applies the minimax theorem round by round to write the value as an expected supremum of a sum of martingale differences, and then symmetrizes, replacing the conditional expectations by tangent sequences and the differences by $\epsilon_t$ times tree-indexed function values; the factor $2$ comes from the Lipschitz property of the absolute loss (sequential contraction). For the lower bound, the adversary plays along a tree $\mathbf{x}$ and chooses $y_t = \epsilon_t$ uniformly at random, so that any learner suffers expected loss $T$ while the best $f$ attains $T - \sup_f \sum_t \epsilon_t f(\mathbf{x}_t(\epsilon_{1:t-1}))$.

Key unstated prerequisites needed before this node is ready for formalization:

- The minimax theorem applied to each round of an online game (with randomized learners).
- Sequential symmetrization and tree-indexed Rademacher processes.
- Sequential contraction for Lipschitz losses.

## Depends on

- [Rademacher generalization bound for bounded function classes](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)
- [The Littlestone dimension is the optimal mistake bound](../../the-littlestone-dimension-is-the-optimal-mistake-bound.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, "Online learning via sequential complexities", Journal of Machine Learning Research 16 (2015), 155–186, [jmlr.org](https://jmlr.org/papers/v16/rakhlin15a.html) (characterization of the value of supervised online learning by sequential Rademacher complexity).
