# Kihlstrom–Mirman multivariate risk aversion

Kihlstrom and Mirman extended the Arrow–Pratt comparison to many commodities: among utilities with the same ordinal preferences, one is more risk averse exactly when it is a concave transformation of the other.

**Setting.** Let $C \subseteq \mathbb{R}^L$ be a convex set of commodity bundles and $u_1, u_2 \colon C \to \mathbb{R}$ continuous von Neumann–Morgenstern utilities representing the same ordinal preference on sure bundles, so $u_1 = k \circ u_2$ for some strictly increasing $k$ on the range of $u_2$. Say $u_1$ is *more risk averse* than $u_2$ if for every lottery $p$ on $C$ with finite support and every sure bundle $x \in C$, $\mathbb{E}_p u_2 \le u_2(x)$ implies $\mathbb{E}_p u_1 \le u_1(x)$.

**Theorem (Kihlstrom and Mirman 1974).** The utility $u_1$ is more risk averse than $u_2$ if and only if $k$ is concave.

**Remarks.** Equivalently, every sure bundle that $u_2$ weakly prefers to a lottery is also weakly preferred by $u_1$. If $u_1$ and $u_2$ represent different ordinal preferences there is no comparable notion, which is why ordinal equivalence is assumed.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kihlstrom, R. E. and Mirman, L. J. (1974). Risk aversion with many commodities. Journal of Economic Theory 8, 361-388.](https://doi.org/10.1016/0022-0531(74)90091-x)
