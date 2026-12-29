# Testing for a red and a blue point at distance at most one

Fix an integer $d\ge 3$ and put $h=\lceil d/2\rceil$. Let $R$ and $B$ be sets of $n\ge 1$ red and $n$ blue points, respectively, in $\mathbb{R}^d$. A deterministic real RAM algorithm can decide in worst-case time $O(n^{2h/(h+1)})$ whether some $r\in R$ and $b\in B$ have Euclidean distance $\lVert r-b\rVert_2\le 1$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md): the real RAM definition only.

## Proof depends on

- Lifting the distance test to dimension $d+1$ and the test for a point above a hyperplane (Chan and Zheng, §6.3, proof of Corollary 6.4(a), and §5.3, Theorem 5.5).

## Sources

- T. M. Chan and D. W. Zheng, [*Hopcroft’s Problem, Log-Star Shaving, 2D Fractional Cascading, and Decision Trees*](https://doi.org/10.1137/1.9781611977073.10), SODA 2022, 190–210, read in [arXiv:2111.03744v2](https://arxiv.org/html/2111.03744v2), §§4.3 and 5.3 (the time bound and real RAM convention), §6.3, Corollary 6.4(a).
