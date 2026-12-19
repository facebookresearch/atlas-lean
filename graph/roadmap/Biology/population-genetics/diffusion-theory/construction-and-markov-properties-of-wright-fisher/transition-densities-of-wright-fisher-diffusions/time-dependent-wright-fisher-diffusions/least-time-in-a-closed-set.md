# A nonempty closed set of times bounded below has a first time

Let $I$ be a linearly ordered set with its order topology. Assume that every nonempty subset bounded below has an infimum in $I$ and every nonempty subset bounded above has a supremum in $I$.

If $H \subseteq I$ is closed, nonempty and bounded below, then $\inf H$ is the least element of $H$:

$$\inf H \in H \qquad\text{and}\qquad \inf H \le t \quad\text{for every } t \in H.$$

## Sources

- Mathlib, [`IsClosed.isLeast_csInf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Monotone.lean#L415-L435).
