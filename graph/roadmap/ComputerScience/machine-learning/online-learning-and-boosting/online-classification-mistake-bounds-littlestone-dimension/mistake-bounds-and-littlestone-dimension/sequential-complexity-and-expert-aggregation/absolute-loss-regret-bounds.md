# Two-sided supervised regret bounds for absolute loss

Let $X$ be nonempty and $\varnothing\ne\mathcal F\subseteq[-1,1]^X$. In the improper supervised game, let both predictions and outcomes range over $[-1,1]$ and take the loss to be $\ell(\hat y,y)=|\hat y-y|$. For every integer $T\ge 1$,

$$
\mathfrak R_T(\mathcal F)\le \frac{V_T^S(\mathcal F)}{T}\le 2\mathfrak R_T(\mathcal F).
$$

## Expansion

The lower bound has no page yet. Give it a planned page and link it under `## Proof depends on`:

- the lower bound on the game value from a particular law of the adversary's moves in the dual expression (§2, equation (2), p. 157, as used in the proof of Proposition 9, Appendix B, p. 178).

## Depends on

- [Minimax value of online prediction](minimax-value-of-online-prediction.md)
- [Sequential Rademacher complexity](sequential-rademacher-complexity.md)

## Proof depends on

- [Supervised regret bound for convex Lipschitz losses](convex-lipschitz-supervised-regret.md)
- [Z-valued trees for sequential prediction](sign-indexed-tree.md)
- [Product Rademacher distribution](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-product-distribution.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §2, equation (2), p. 157; §5.1, Proposition 9, the two comparisons with the game value in (12), p. 163; Appendix B, proof of Proposition 9, p. 178.
