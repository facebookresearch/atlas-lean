# Samuelson's nonsubstitution theorem

Let $(\mathcal{A}_1, \dots, \mathcal{A}_n)$ be a productive open Leontief technology, as in [Open Leontief production technology](open-leontief-production-technology.md). Then there is a technique with input matrix $\hat A$ and labor vector $\hat \ell$ such that $\hat A$ is productive and, for every $y \in \mathbb{R}^n_{+}$, the minimum labor input over all production plans that produce $y$ equals

$$\hat \ell\, (I - \hat A)^{-1} y,$$

attained by operating only the activities of this technique, at the gross outputs $x = (I - \hat A)^{-1} y$. Moreover, the price vector $\hat p = \hat \ell\, (I - \hat A)^{-1}$ (with the wage normalized to $1$) satisfies $\hat p = \hat p \hat A + \hat \ell$ and $\hat p_j \le \hat p \cdot a + \ell$ for every good $j$ and every activity $(a, \ell) \in \mathcal{A}_j$, and it does not depend on $y$.

## Remarks

In an open Leontief economy with a single primary factor and no joint production, one technique minimizes the labor needed for every final demand at once, so the efficient technique and the associated prices do not depend on the composition of demand. Samuelson announced the theorem in 1951, and Arrow's chapter in the same volume proves it in the general case. Extensions to dynamic economies and to economies with durable capital goods are in J. A. Mirrlees, "The Dynamic Nonsubstitution Theorem", *The Review of Economic Studies* 36(1):67–76, 1969, [doi:10.2307/2296343](https://doi.org/10.2307/2296343), and J. E. Stiglitz, "Non-Substitution Theorems with Durable Capital Goods", *The Review of Economic Studies* 37(4):543–553, 1970, [doi:10.2307/2296484](https://doi.org/10.2307/2296484).

## Depends on

- [Open Leontief production technology](open-leontief-production-technology.md)

## Proof depends on

- [Productive matrices, spectral radius and the Leontief inverse](productive-matrix-spectral-radius-leontief-inverse.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)
- [Invertibility of 1 − A when row sums are below one](../../general-equilibrium/leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)
- [Leontief inverse is nonnegative when row sums are below one](../../general-equilibrium/leontief-input-output-model/inv-one-sub-nonneg-of-row-sum-lt-one.md)
- [Leontief balance condition for gross output](../../general-equilibrium/leontief-input-output-model/is-gross-output.md)

## Expansion

A proof must establish the following steps.

1. (Productive matrices.) For a productive input matrix $A$, the matrix $I - A$ is invertible with $(I - A)^{-1} = \sum_{k \ge 0} A^k \ge 0$, by the planned lemma on productive matrices; for a productive $x$, the three row-sum pages apply to $\operatorname{diag}(x)^{-1} A \operatorname{diag}(x)$, whose row sums $(A x)_i / x_i$ are below one.
2. (Choice of technique.) Starting from a technique with a productive matrix, repeatedly replace the activity for a good $j$ by an activity $(a, \ell) \in \mathcal{A}_j$ with $\hat p \cdot a + \ell < \hat p_j$, where $\hat p$ is the current price vector. Each replacement keeps the input matrix productive and lowers the price vector in the componentwise order, strictly in coordinate $j$; since there are finitely many techniques, the procedure stops at a technique satisfying the stated price inequalities.
3. (Lower bound.) For any plan producing $y$, the price inequalities give that its labor input is at least $\hat p$ applied to its net output, which is at least $\hat p \cdot y$ because $\hat p \ge 0$.
4. (Attainment.) The gross outputs $x = (I - \hat A)^{-1} y$ satisfy the Leontief balance condition $x = \hat A x + y$, so operating the chosen technique at $x$ produces exactly $y$, with labor input $\hat \ell\, (I - \hat A)^{-1} y = \hat p \cdot y$.

## Sources

- Kenneth J. Arrow, "Alternative Proof of the Substitution Theorem of Leontief Models in the General Case", Ch. IX of T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951, pp. 155–164.
- Paul A. Samuelson, "Abstract of a Theorem Concerning Substitutability in Open Leontief Models", Ch. VII of T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951, pp. 142–146.
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Appendix A to Chapter 5, Proposition 5.AA.2 (the nonsubstitution theorem, p. 159).
