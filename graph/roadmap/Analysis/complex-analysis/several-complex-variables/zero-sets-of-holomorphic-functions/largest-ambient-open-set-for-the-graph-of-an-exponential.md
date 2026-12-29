# Largest ambient open set for the graph of an exponential

In $\mathbb C^2$ let $U=\{(z,w):z\ne0\}$ and consider the graph

$$X=\{(z,w)\in U:w=\exp(1/z)\}.$$

Then $X$ is a complex analytic subvariety of $U$, but the same set $X$ is not an analytic subvariety of any open $V\subseteq\mathbb C^2$ strictly containing $U$. Here being a subvariety of an ambient open set means being locally the common zero set of holomorphic functions near **every** point of that open set, not just near points of $X$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=183), v4.5 (December 9, 2026), §6.5, Example 6.5.3, printed p. 183, for the graph and its ambient-open-set assertion; the example is stated without proof. See also [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182), for the local common-zero condition.
- Pinned Mathlib supplies [complex differentiability of inversion off zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L63-L65).
