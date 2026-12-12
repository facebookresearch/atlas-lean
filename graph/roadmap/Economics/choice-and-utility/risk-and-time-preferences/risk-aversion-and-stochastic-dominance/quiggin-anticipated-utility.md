# Quiggin anticipated (rank-dependent) utility

Quiggin introduced rank-dependent probability weighting so that nonlinear treatment of probabilities no longer violates first-order stochastic dominance, and he axiomatized the resulting anticipated utility.

**Setting.** Simple lotteries on a nondegenerate interval $I$ are evaluated by the rank-dependent functional $V$ with utility $u$ and weighting function $w$. Lottery $p$ first-order dominates $q$ if $p(\{x : x \ge t\}) \ge q(\{x : x \ge t\})$ for every $t \in \mathbb{R}$.

**Theorem (Quiggin 1982).** (i) If $u$ and $w$ are nondecreasing, then $V(p) \ge V(q)$ whenever $p$ first-order dominates $q$; if $u$ and $w$ are strictly increasing and in addition $p \ne q$, then $V(p) > V(q)$. (ii) A preference on simple lotteries satisfying weak order, continuity, first-order dominance monotonicity with strict preference for a larger sure prize and for strict dominance, and Quiggin's independence axiom for rank-ordered certainty-equivalent mixtures is represented by a rank-dependent functional with strictly increasing $u$, unique up to a positive affine transformation, and a unique weighting $w$; in Quiggin's original axioms $w(1/2) = 1/2$.

**Remarks.** Part (i) follows from $V(p) = u(x_1) + \sum_{i \ge 2} (u(x_i) - u(x_{i-1}))\,w(D_i)$ on a common grid of outcomes. Later axiomatizations remove the restriction $w(1/2) = 1/2$.

## Depends on

- [Rank-dependent utility functional](rank-dependent-utility-functional.md)

## Proof depends on

- [Rank-dependent utility functional](rank-dependent-utility-functional.md)

## Expansion

- Rewrite both lotteries on the union of their supports and use the decumulative form; dominance raises every $D_i$ and $w$ is monotone.
- For the axiomatization, use certainty equivalents to build $u$ on sure outcomes and the rank-ordered independence axiom to show that the weight attached to a decumulative probability is independent of the outcomes.
- Continuity and monotonicity give uniqueness of $w$ and affine uniqueness of $u$.

## Sources

- [Quiggin, J. (1982). A theory of anticipated utility. Journal of Economic Behavior and Organization 3, 323-343.](https://doi.org/10.1016/0167-2681(82)90008-7)
