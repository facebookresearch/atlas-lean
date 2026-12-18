# Net reproductive number of a Leslie model

For a Leslie model with $m\ge 1$ classes, let the transition matrix $T$ have entries $T_{i+1,i}=t_i\in[0,1]$ for $1\le i<m$ and zero elsewhere. Let the fertility matrix $F$ have entries $F_{1i}=f_i\ge 0$ for $1\le i\le m$ and zero elsewhere. If $Q$ is the next-generation matrix, then its spectral radius, the net reproductive number $R_0$, is the sum of fertility at each class weighted by survival from class $1$ to that class:

$$R_0=\rho(Q)=\sum_{i=1}^m f_i\prod_{j=1}^{i-1}t_j.$$

The empty product for $i=1$ is $1$.

## Depends on

- [Projection matrix from transition and fertility](population-projection-matrix.md)
- [Next-generation matrix for a class-structured population](lifetime-next-generation-matrix.md)

## Proof depends on

None.

## Sources

- C.-K. Li and H. Schneider, "Applications of Perron–Frobenius theory to population dynamics", Journal of Mathematical Biology 44 (2002), 450–462, doi:10.1007/s002850100132, arXiv:math/0109008v1, Section 5, identification of $R_0$ with the $(1,1)$ entry of $Q$ and equation (14) at $s=1$.
