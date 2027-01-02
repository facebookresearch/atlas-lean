# Peleg: continuous order-preserving functions for spacious partial orders

Peleg found conditions under which an incomplete strict preference on a topological space has a continuous function that strictly increases along every strict comparison, without representing incomparabilities.

**Setting.** Let $X$ be a topological space and $\succ$ a strict partial order on $X$ (irreflexive and transitive). Assume there is a countable subset $D$ of $X$ such that every $x\succ y$ has some $d\in D$ with $x\succ d\succ y$. For $x \in X$ put $L(x) = \{y : x \succ y\}$. Assume each $L(x)$ is open, and that $\succ$ is *spacious*: $x \succ y$ implies $\overline{L(y)} \subseteq L(x)$, where the bar denotes closure.

**Theorem (Peleg 1970).** There is a continuous $u \colon X \to \mathbb{R}$ such that $x \succ y$ implies $u(x) > u(y)$.

**Remarks.** The function need not satisfy the converse, since no comparison of values is required solely by incomparability. The topology can still tie such values: on an indiscrete two-point antichain every continuous function is constant. Without spaciousness, open lower sections alone do not guarantee a continuous strictly increasing function.

## Depends on

None.

## Proof depends on

None.

## Expansion

- For each ordered pair $e\succ d$ in $D$, interpolate a dyadic chain between $d$ and $e$ using order separability. Spaciousness nests the closures of their open lower sections.
- Use these nested rays to build a continuous isotone function equal to zero on $\overline{L(d)}$ and one outside $L(e)$. The rays are downward closed, so the threshold construction is isotone.
- Take a uniformly convergent positive weighted sum of these countably many functions. For any $x\succ y$, choose $x\succ e\succ d\succ y$ in the preceding construction to obtain a strictly separating summand.

## Sources

- [Peleg, B. (1970). Utility functions for partially ordered topological spaces. Econometrica 38, 93.](https://doi.org/10.2307/1909243)
