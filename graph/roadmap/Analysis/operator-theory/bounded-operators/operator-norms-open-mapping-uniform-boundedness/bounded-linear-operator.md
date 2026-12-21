# Bounded linear operator between normed spaces, and its operator norm

Let $X$ and $Y$ be normed spaces over the same field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$. A linear map $T\colon X \to Y$ is *bounded* if there is a constant $c \ge 0$ such that $\|Tx\| \le c\,\|x\|$ for every $x \in X$.

For a bounded linear map $T$, the set $\{\|Tx\| : x \in X,\ \|x\| \le 1\}$ is nonempty and bounded above by $c$. Its supremum

$$\|T\| = \sup\{\|Tx\| : x \in X,\ \|x\| \le 1\}$$

is the *operator norm* of $T$. The set of all bounded linear maps $X \to Y$ is denoted $\mathcal{B}(X, Y)$.

## Depends on

- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Existence of suprema in the real line](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-supremum-existence.md): the values $\|Tx\|$ on the closed unit ball form a nonempty set of reals bounded above by $c$.

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4*, [`IsBoundedLinearMap`, `IsLinearMap.with_bound` and `IsBoundedLinearMap.toContinuousLinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L82-L110). The predicate uses a positive bound; `with_bound` also accepts $c = 0$.
- The mathlib Community, *mathlib4*, [`ContinuousLinearMap.sSup_unitClosedBall_eq_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/NNNorm.lean#L221-L224) for the supremum formula on the closed unit ball.
- John B. Conway, A Course in Functional Analysis, 2nd edition, Graduate Texts in Mathematics, vol. 96, Springer-Verlag, 1990 (not read; unverified).
