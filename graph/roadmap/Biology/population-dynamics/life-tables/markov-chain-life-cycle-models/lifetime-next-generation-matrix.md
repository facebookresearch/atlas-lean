# Next-generation matrix for a class-structured population

Let $T$ and $F$ be the transition and fertility matrices of a population model with $m\ge 1$ classes. Write $\rho(A)$ for the maximum modulus of the complex eigenvalues of a square matrix $A$. When $\rho(T)<1$, define the next-generation matrix to be $Q=F(I-T)^{-1}$, where $I$ is the $m\times m$ identity matrix. Demographically, for $1\le i,j\le m$, $Q_{ij}$ represents the expected total number of class-$i$ newborns produced directly over the lifetime of one individual initially in class $j$.

## Depends on

- [Projection matrix from transition and fertility](population-projection-matrix.md)

## Proof depends on

None.

## Sources

- C.-K. Li and H. Schneider, "Applications of Perron–Frobenius theory to population dynamics", Journal of Mathematical Biology 44 (2002), 450–462, doi:10.1007/s002850100132, arXiv:math/0109008v1, Section 1, paragraph following equation (5).
