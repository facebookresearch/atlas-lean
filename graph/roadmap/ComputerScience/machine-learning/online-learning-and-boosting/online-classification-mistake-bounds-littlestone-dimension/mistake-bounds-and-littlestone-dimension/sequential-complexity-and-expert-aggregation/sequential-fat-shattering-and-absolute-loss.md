# Sequential fat-shattering and learnability under absolute loss

Let $X$ be nonempty and $\varnothing\ne\mathcal F\subseteq[-1,1]^X$. At scale $\alpha>0$, a depth $d$ tree $\mathbf x$ with labels in $X$ is sequentially $\alpha$-shattered if some real-valued tree $\mathbf s$ of the same depth satisfies

$$
\forall\varepsilon\in\{-1,1\}^d\ \exists f\in\mathcal F\ \forall t\in\{1,\ldots,d\},\qquad
\varepsilon_t\bigl(f(\mathbf x_t(\varepsilon))-\mathbf s_t(\varepsilon)\bigr)\ge\alpha/2.
$$

Finiteness of the sequential fat-shattering dimension at this scale means that the positive integers $d$ for which such a tree exists are bounded. The following are equivalent:

1. The class is online learnable in the improper supervised game with predictions and outcomes in $[-1,1]$ and absolute loss.
2. $\mathfrak R_T(\mathcal F)\to 0$ as $T\to\infty$.
3. The sequential fat-shattering dimension is finite at every scale $\alpha>0$.

## Expansion

- Separate the definition of sequential fat-shattering from the learnability criterion.
- State the dual game formula and the sequential symmetrization inequality used in [Sequential complexity of the loss class bounds minimax regret](loss-class-regret-bound.md).
- Separate the bounded-slope symmetrization in [Supervised regret bound for convex Lipschitz losses](convex-lipschitz-supervised-regret.md) from the logarithmic contraction estimate for sequential complexities.
- Define pathwise sequential covers and integrated complexity, then give the entropy integral and the covering bound in terms of fat-shattering.
- State the remaining comparisons in Proposition 9, including the lower bound on complexity at a fixed scale: the fat-shattering lower bound and the integrated complexity upper bound in equation (12), linked under `## Proof depends on` once they have pages.
- Relate binary shattering to [Littlestone Dimension](../../../../pac-learning/replicable-private-and-universal-learning/littlestone-dimension.md), distinguishing the label and loss conventions in [Online classification protocol, mistakes and regret](../../../online-classification-protocol-mistakes-and-regret.md).

## Depends on

- [Z-valued trees for sequential prediction](sign-indexed-tree.md)
- [Sequential Rademacher complexity](sequential-rademacher-complexity.md)
- [Minimax value of online prediction](minimax-value-of-online-prediction.md)

## Proof depends on

- [Two-sided supervised regret bounds for absolute loss](absolute-loss-regret-bounds.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §2, Theorem 1, p. 157; §3, equation (3), p. 159; covering numbers, pp. 159–160; shattering, pp. 160–161; §4, Corollary 5, p. 161; §5.1, Proposition 9 and Theorem 10 (equivalence of items 1–3), pp. 163–164; Appendix B, proofs of Theorem 8, Proposition 9 and Theorem 10, pp. 175–179.
