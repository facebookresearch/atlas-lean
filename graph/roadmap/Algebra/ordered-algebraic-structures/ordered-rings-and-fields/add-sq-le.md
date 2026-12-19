# Square of a sum is at most twice the sum of the squares

Let $R$ be a nontrivial semiring with a linear order in which $0 \le 1$, adding an element on either side preserves and
reflects $\le$, multiplying on either side by an element $c > 0$ is strictly increasing, and $a \le b$ implies
$b = a + c$ for some $c \in R$. Linearly ordered rings such as $\mathbb Z$, $\mathbb Q$ and $\mathbb R$ are examples, and
so is $\mathbb N$. For all $a, b \in R$,

$$(a + b)^2 \le 2\,(a^2 + b^2).$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`add_sq_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Basic.lean#L121 "add_sq_le").
