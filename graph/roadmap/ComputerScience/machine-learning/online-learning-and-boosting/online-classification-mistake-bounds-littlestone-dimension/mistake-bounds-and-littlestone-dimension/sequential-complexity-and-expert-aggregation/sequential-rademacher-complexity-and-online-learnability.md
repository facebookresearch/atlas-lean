# Sequential Rademacher complexity characterizes online learnability

For online prediction against an adaptive adversary, the minimax regret is controlled above and below by the sequential Rademacher complexity, so a class is online learnable exactly when its sequential fat-shattering dimension is finite at every scale.

**Theorem (sequential Rademacher complexity and online learnability).** Let $\mathcal{F}$ be a class of functions $\mathcal{X} \to [-1, 1]$. An $\mathcal{X}$-valued tree of depth $T$ is a sequence $\mathbf{x} = (\mathbf{x}_1, \dots, \mathbf{x}_T)$ of maps $\mathbf{x}_t : \{\pm 1\}^{t-1} \to \mathcal{X}$, and the sequential Rademacher complexity is

$$
\mathfrak{R}_T(\mathcal{F}) = \sup_{\mathbf{x}} \mathbb{E}_{\varepsilon} \Bigl[ \sup_{f \in \mathcal{F}} \frac1T \sum_{t=1}^{T} \varepsilon_t f\bigl( \mathbf{x}_t(\varepsilon_1, \dots, \varepsilon_{t-1}) \bigr) \Bigr],
$$

with $\varepsilon_1, \dots, \varepsilon_T$ independent uniform signs. For online supervised learning with outcomes $y_t \in [-1, 1]$ and a loss $\ell(\cdot, y)$ that is convex and $L$-Lipschitz, the minimax average regret $\mathcal{V}_T(\mathcal{F})$ of an improper learner against an adaptive adversary satisfies

$$
\mathcal{V}_T(\mathcal{F}) \le 2 L \, \mathfrak{R}_T(\mathcal{F}),
$$

and for the absolute loss $\mathcal{V}_T(\mathcal{F}) \ge \mathfrak{R}_T(\mathcal{F})$. Consequently the following are equivalent for real-valued classes: $\mathcal{F}$ is online learnable with the absolute loss ($\mathcal{V}_T \to 0$); $\mathfrak{R}_T(\mathcal{F}) \to 0$; and the sequential fat-shattering dimension of $\mathcal{F}$ is finite at every scale $\alpha > 0$. For $\{\pm 1\}$-valued classes with the absolute loss, this specializes to the existing characterization of agnostic online learnability by finiteness of the Littlestone dimension, which this page uses as background and does not restate as a new result.

## Expansion

The upper bound comes from a minimax (von Neumann) interchange of the online game, which turns the regret into a supremum over adversary trees of an empirical-process quantity, followed by sequential symmetrization that introduces the tree-indexed Rademacher signs; the Lipschitz contraction for trees removes the loss. The lower bound plays random signs along a worst tree. The equivalence uses a sequential Dudley entropy integral bounding $\mathfrak{R}_T$ by sequential covering numbers, which are controlled by the sequential fat-shattering dimension. The binary specialization is the existing Littlestone-dimension characterization linked below. Pages needed: trees and the sequential minimax theorem, sequential symmetrization, contraction for sequential complexities, sequential covering numbers and the combinatorial bound, and the reduction to the Littlestone dimension.

## Depends on

- [Agnostic online learnability is characterized by the Littlestone dimension](../../agnostic-online-learnability-is-characterized-by-the-littlestone-dimension.md)

## Proof depends on

- [Agnostic online learnability is characterized by the Littlestone dimension](../../agnostic-online-learnability-is-characterized-by-the-littlestone-dimension.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, *Online learning via sequential complexities*, Journal of Machine Learning Research 16, 155-186, 2015, Theorems 7, 8 and 10 and Proposition 9. [jmlr.org](https://jmlr.org/papers/v16/rakhlin15a.html)
