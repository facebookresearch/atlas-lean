# Supervised regret bound for convex Lipschitz losses

Let $X$ be nonempty, $Y=[-1,1]$ and $\varnothing\ne\mathcal F\subseteq Y^X$. Suppose $\ell:Y\times Y\to\mathbb R$ is convex in the prediction for each fixed outcome and, for some $L\ge 0$,

$$
|\ell(u,y)-\ell(v,y)|\le L|u-v|\qquad (u,v,y\in Y).
$$

For each integer $T\ge 1$, the improper supervised game satisfies

$$
\frac{V_T^S(\mathcal F)}{T}\le 2L\,\mathfrak R_T(\mathcal F).
$$

The complexity is that of the predictors on $X$-valued trees, not of their losses on input and outcome pairs.

## Expansion

The cited proof of Theorem 8 uses two steps that have no page yet. Give each a planned page and link both under `## Proof depends on`:

- the minimax interchange for predictions in $[-1,1]$ and distributions on slopes in $[-L,L]$ (Appendix A, pp. 171–172, as used in the proof of Theorem 8);
- symmetrization of the bounded slopes, with the nested suprema it produces written as a supremum over trees (Appendix B, equations (25)–(28) and the end of the proof of Theorem 8, pp. 175–178).

## Depends on

- [Minimax value of online prediction](minimax-value-of-online-prediction.md)
- [Sequential Rademacher complexity](sequential-rademacher-complexity.md)
- [Z-valued trees for sequential prediction](sign-indexed-tree.md)

## Proof depends on

- [Subdifferential of a convex function](../../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §5.1, Theorem 8, p. 163; Appendix A, pp. 171–172; Appendix B, proof of Theorem 8, pp. 175–178.
