# Rader: upper semicontinuous utility on second-countable spaces

Rader showed that a complete preorder on a second-countable space whose strict lower contour sets are open always has an upper semicontinuous numerical representation, with no connectedness assumption.

**Setting.** Let $X$ be a topological space with a countable base and $\succsim$ a complete preorder on $X$. Call $\succsim$ *upper semicontinuous* if for every $x$ the set $\{y : x \succ y\}$ is open, equivalently $\{y : y \succsim x\}$ is closed. A function $u$ is upper semicontinuous if $\{y : u(y) < c\}$ is open for every real $c$.

**Theorem (Rader 1963).** Every upper semicontinuous complete preorder on a second-countable space has an upper semicontinuous utility $u \colon X \to \mathbb{R}$, that is, $x \succsim y \iff u(x) \ge u(y)$.

**Remarks.** The symmetric statement holds for lower semicontinuity. Debreu's theorem gives a continuous utility when both contour sets are closed.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Enumerate a countable base $O_1, O_2, \dots$ and set $u_0(x) = \sum_{n \in N(x)} 2^{-n}$, where $N(x)$ is the set of $n$ with $O_n \subseteq \{y : x \succ y\}$.
- If $x \succsim y$ then $N(y) \subseteq N(x)$; if $x \succ y$, a base set around $y$ inside the open set $\{z : x \succ z\}$ belongs to $N(x)$ but not $N(y)$, so $u_0$ represents $\succsim$.
- Compose $u_0$ with a suitable strictly increasing transformation that makes every remaining gap of its range open (Debreu's gap lemma), which makes the representation upper semicontinuous.

## Sources

- [Rader, T. (1963). The existence of a utility function to represent preferences. Review of Economic Studies 30, 229.](https://doi.org/10.2307/2296323)
