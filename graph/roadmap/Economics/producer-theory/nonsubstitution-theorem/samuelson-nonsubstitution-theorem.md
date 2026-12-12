# Samuelson's Nonsubstitution Theorem

In an open Leontief economy with a single primary factor and no joint production, one technique minimizes the labor needed for every final demand at once, so the efficient technique and the associated prices do not depend on the composition of demand. Samuelson stated the theorem in 1951; Mirrlees (1969) and Stiglitz (1970) extended it to dynamic economies and to economies with durable capital goods.

## Statement

Let $(\mathcal{A}_1, \dots, \mathcal{A}_n)$ be a productive open Leontief technology, as in [Open Leontief Production Technology](open-leontief-production-technology.md). Then there is a technique with input matrix $\hat A$ and labor vector $\hat \ell$ such that $\hat A$ is productive and, for every $y \in \mathbb{R}^n_{+}$, the minimum labor input over all production plans that produce $y$ equals

$$\hat \ell\, (I - \hat A)^{-1} y,$$

attained by operating only the activities of this technique, at the gross outputs $x = (I - \hat A)^{-1} y$. Moreover, the price vector $\hat p = \hat \ell\, (I - \hat A)^{-1}$ (with the wage normalized to $1$) satisfies $\hat p = \hat p \hat A + \hat \ell$ and $\hat p_j \le \hat p \cdot a + \ell$ for every good $j$ and every activity $(a, \ell) \in \mathcal{A}_j$, and it does not depend on $y$.

## Depends on

- [Open Leontief Production Technology](open-leontief-production-technology.md)

## Proof depends on

- [Open Leontief Production Technology](open-leontief-production-technology.md)

## Expansion

A proof must establish the following steps.

1. (Productive matrices: Neumann series and Perron–Frobenius bound.) A nonnegative matrix $A$ is productive if and only if its spectral radius is less than $1$, if and only if $I - A$ is invertible with $(I - A)^{-1} = \sum_{k \ge 0} A^k \ge 0$ entrywise. If $x \ge 0$ and $x - A x$ has positive coordinates, then $x$ has positive coordinates and $A x \le \theta x$ for $\theta = \max_i (A x)_i / x_i \lt 1$; in the weighted norm $\lVert z \rVert_x = \max_i \lvert z_i \rvert / x_i$ the matrix $A$ has operator norm at most $\theta$, so its spectral radius is at most $\theta$ and the Neumann series converges. Conversely, if the spectral radius is less than $1$, the Neumann series converges to a nonnegative inverse of $I - A$, and with $\mathbf{1}$ the all-ones vector, $x = (I - A)^{-1} \mathbf{1}$ satisfies $x - A x = \mathbf{1}$.
2. (Choice of technique.) Starting from a technique with a productive matrix, repeatedly replace the activity for a good $j$ by an activity $(a, \ell) \in \mathcal{A}_j$ with $\hat p \cdot a + \ell < \hat p_j$, where $\hat p$ is the current price vector. Each replacement keeps the input matrix productive and lowers the price vector in the componentwise order, strictly in coordinate $j$; since there are finitely many techniques, the procedure stops at a technique satisfying the stated price inequalities.
3. (Lower bound.) For any plan producing $y$, the price inequalities give that its labor input is at least $\hat p$ applied to its net output, which is at least $\hat p \cdot y$ because $\hat p \ge 0$.
4. (Attainment.) Operating the chosen technique at gross outputs $(I - \hat A)^{-1} y$ produces exactly $y$ with labor input $\hat \ell\, (I - \hat A)^{-1} y = \hat p \cdot y$.

## Sources

- Paul A. Samuelson, "Abstract of a Theorem Concerning Substitutability in Open Leontief Models", in T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951.
- James A. Mirrlees, "The Dynamic Nonsubstitution Theorem", *The Review of Economic Studies* 36(1):67–76, 1969, [doi:10.2307/2296343](https://doi.org/10.2307/2296343).
- Joseph E. Stiglitz, "Non-Substitution Theorems with Durable Capital Goods", *The Review of Economic Studies* 37(4):543–553, 1970, [doi:10.2307/2296484](https://doi.org/10.2307/2296484).
