# Small-urn covariance formula

For real square matrices $U,V$ of size $d+1$ and real
numbers $a_0,\ldots,a_d$, write $u_i$ for column $i$ of $U$ and $v_i$ for row $i$ of $V$.
The matrix is

$$\sum_{i,j=1}^d \frac{a_0 a_i a_j}{a_0-a_i-a_j}
  (u_i^\top \operatorname{diag}(v_0) u_j)\,v_i^\top v_j.$$

The sum is zero for $d=0$. Division by zero gives zero; for a strictly balanced small urn all
these denominators are positive.

## Sources

- [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and pitchforks for random phylogenetic trees* (Theorem 2) (not read; unverified)](<https://doi.org/10.1007/s00285-021-01667-2>).
