# Three-set integer 3SUM

The input is three finite sets $A,B,C$ of integers. Its size is $n=|A|+|B|+|C|$. Answer yes exactly when

$$
\exists (a,b,c)\in A\times B\times C,\qquad a+b=c.
$$

The choices are by set, not by distinct value. In the zero-sum convention the test is whether the set of solutions for $(A,B,-C)$ is nonempty, where $-C=\{-c:c\in C\}$.

## Depends on

- [Solutions of 3SUM on three sets](../../../algebraic-and-numerical-algorithms/three-sum-reductions/three-sum-solutions.md)

## Proof depends on

This is a decision problem definition.

## Sources

- Joseph S. B. Mitchell and Joseph O’Rourke, [*Computational Geometry Column 42*](https://arxiv.org/abs/cs/0108021v1), SIGACT News 32(3), 2001, arXiv version, p. 2, problem 11 (integer sets and total size).
- Timothy M. Chan, [*More Logarithmic-Factor Speedups for 3SUM, (median,+)-Convolution, and Some Geometric 3SUM-Hard Problems*](https://tmc.web.engr.illinois.edu/3sum.pdf), ACM Transactions on Algorithms 16(1), 2020, author’s version of 9 September 2019, §1, p. 1, footnote 1 (negation convention).
