# Saddle point on a product of sets

Let $E$ and $F$ be types, $X \subseteq E$, $Y \subseteq F$, $\beta$ a preorder and $f : E \to F \to \beta$. A pair $(a, b) \in E \times F$ is a *saddle point of $f$ on $X \times Y$* if

$$f(a, y) \le f(x, b) \qquad \text{for all } x \in X \text{ and } y \in Y.$$

The definition does not require $a \in X$ or $b \in Y$.

## Sources

- Mathlib, [IsSaddlePointOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SaddlePoint.lean#L47 "IsSaddlePointOn"), module `Mathlib.Order.SaddlePoint`, at the pinned Mathlib commit.
