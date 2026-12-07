# Second moments of cherry and pitchfork counts

This page is about the variances and the covariance of the numbers of cherries and pitchforks in a random tree grown under Ford's alpha model. It asks for their expansions in the number of leaves $n$, up to a small error term.

**Setting.** Under Ford's alpha model with parameter $\alpha \in [0,1]$ (each new leaf attaches to a pendant edge with weight $1-\alpha$ and to any other edge with weight $\alpha$, total weight $n-\alpha$ for a tree with $n$ leaves), let $C_n$ and $A_n$ be the numbers of cherries (two-leaf fringe subtrees) and pitchforks (three-leaf fringe subtrees) of the tree $T_n$ with $n$ leaves. $\operatorname{Var}$ denotes variance and $\operatorname{Cov}$ covariance. An identity holds up to $O(n^{-2(1-\alpha)})$ when the difference of its two sides is at most a constant (depending on $\alpha$) times $n^{-2(1-\alpha)}$ in absolute value, for all $n$.

**Theorem.** Up to $O(n^{-2(1-\alpha)})$,

$$\operatorname{Var}(C_n) = \frac{(1-\alpha)(2-\alpha)}{(3-2\alpha)^2(5-4\alpha)}\,(n - \alpha),\qquad \operatorname{Cov}(A_n,C_n) = -\frac{(1-\alpha)(2-\alpha)(1-2\alpha)}{2(3-2\alpha)^2(5-4\alpha)}\,n - \frac{\alpha(1-\alpha)(2-\alpha)}{(3-2\alpha)^2(5-4\alpha)},$$

$$\operatorname{Var}(A_n) = \frac{(1-\alpha)(69 - 135\alpha + 96\alpha^2 - 24\alpha^3)}{4(3-2\alpha)^2(5-4\alpha)(7-4\alpha)}\,n + \frac{3\alpha(1-\alpha)(1-2\alpha)(5-3\alpha)}{4(3-2\alpha)^2(5-4\alpha)(7-4\alpha)}.$$

## Expansion

Applying the one-step identity of the joint recursion to test functions $\varphi(a,b) \in \{b^2, ab, a^2\}$ yields linear first-order recurrences for the second moments, solved by products of the form $\prod (i-k+\alpha)/(i-\alpha)$, whose $n^{-2(1-\alpha)}$ decay supplies the error terms.

## Sources

- Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for the Ford model", Theoretical Population Biology 149 (2023), 27–38, <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850: Theorem 4.6 (Section 4).
