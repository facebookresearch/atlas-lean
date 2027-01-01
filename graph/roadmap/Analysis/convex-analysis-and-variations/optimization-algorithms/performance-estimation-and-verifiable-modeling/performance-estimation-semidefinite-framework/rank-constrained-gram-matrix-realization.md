# Rank-constrained Gram-matrix realization

Let $m$ and $d$ be positive integers and let $G$ be a real symmetric $m \times m$ matrix.
There exists a real $d \times m$ matrix $P$ with $G = P^\top P$ if and only if $G$ is positive
semidefinite and $\operatorname{rank}(G) \le d$.

Moreover, if $P_1$ and $P_2$ are real $d \times m$ matrices with
$G = P_1^\top P_1 = P_2^\top P_2$, then $P_2 = U P_1$ for some real orthogonal
$d \times d$ matrix $U$, that is, $U^\top U = I_d$.

## Sources

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012, Theorem 7.2.10, [doi:10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 3.2, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
