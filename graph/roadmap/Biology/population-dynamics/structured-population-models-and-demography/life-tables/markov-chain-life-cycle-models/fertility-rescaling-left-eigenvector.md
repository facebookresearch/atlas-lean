# Left eigenvector identity for fertility rescaling

Let $T$ and $F$ be the transition and fertility matrices of a population model with $m\ge 1$ classes and $\rho(T)<1$. Let $Q=F(I-T)^{-1}$ be its next-generation matrix and put $R_0=\rho(Q)>0$. If a nonzero nonnegative column vector $y$ satisfies $y^\top Q=R_0y^\top$, then $y^\top(T+F/R_0)=y^\top$, where $y^\top$ is the transpose of $y$.

## Depends on

- [Projection matrix from transition and fertility](population-projection-matrix.md)
- [Next-generation matrix for a class-structured population](lifetime-next-generation-matrix.md)

## Proof depends on

None.

## Sources

- C.-K. Li and H. Schneider, "Applications of Perron–Frobenius theory to population dynamics", Journal of Mathematical Biology 44 (2002), 450–462, doi:10.1007/s002850100132, arXiv:math/0109008v1, Section 3, proof of Theorem 3.1, left-eigenvector computation for equation (7).
