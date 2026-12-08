# Every incentive-compatible mechanism has a seller-favorable improvement

For a seller of $k \ge 1$ goods and a buyer with additive valuation $x \in \mathbb{R}^k_{\ge 0}$, let $(q,s)$ be an IC mechanism with buyer payoff function $b$ and menu $M = \{(q(x), s(x)) : x \in \mathbb{R}^k_{\ge 0}\}$. Then there is a seller-favorable IC mechanism $(\tilde q, \tilde s)$ with buyer payoff function $\tilde b = b$, payments $\tilde s(x) \ge s(x)$ for every $x$, and menu contained in the closure of $M$ in $[0,1]^k \times \mathbb{R}$.

## Proof sketch

Extend the mechanism to all of $\mathbb{R}^k$ with the same buyer payoff function $b$, which is convex and continuous. At each $x$ take a limit point $(\tilde q(x), \tilde s(x))$ of the bounded sequence $(q(x_n), s(x_n))$ with $x_n = (1 + 1/n)x$; this keeps the payoff function and keeps the menu inside its closure, and $\tilde q(x) \in \partial b(x)$, since a limit of subgradients at points converging to $x$ is a subgradient at $x$ when $b$ is continuous. Since allocations of an incentive-compatible mechanism are subgradients of $b$ (the source's Lemma 14), the monotonicity of subgradients of a convex function, $(g - g')\cdot(x - y) \ge 0$ for $g \in \partial b(x)$ and $g' \in \partial b(y)$, which follows by adding the two subgradient inequalities, gives $\tilde q(x)\cdot x = \max_{g \in \partial b(x)} g\cdot x$, so $\tilde s(x) = \tilde q(x)\cdot x - b(x) \ge q(x)\cdot x - b(x) = s(x)$, which characterizes seller-favorable mechanisms.

## Depends on

- [Selling mechanisms for an additive buyer and maximal revenue](selling-mechanisms-for-an-additive-buyer-and-maximal-revenue.md)

## Proof depends on

- [Subdifferential of a convex function](../../../../Analysis/convex-analysis-and-variations/subdifferential-calculus/convex-subdifferential.md)

## Sources

- Sergiu Hart and Philip J. Reny, "Maximal Revenue with Multiple Goods: Nonmonotonicity and Other Observations", Theoretical Economics 10(3) (2015), 893–922, doi:10.3982/TE1517, Section 1.2, Proposition 1, proved as Proposition 16 in Appendix A.1.
