# Frozen-matrix formula for the Gaussian variance moment polynomial

**Lemma (Bennett–Carbery–Tao, Lemma 4.4).** Let $d,n\geq1$, let $p_1,\ldots,p_n>0$, and let $M_1,\ldots,M_n$ be real symmetric positive-semidefinite $d\times d$ matrices with $M_*=\sum_j p_jM_j$ positive definite. Put $H_j=M_j^{1/2}$. For compactly supported random vectors $w_j\in\mathbb R^d$, put $m_j=\mathbb E[w_j]$. If $S$ is the determinant-weighted variance moment polynomial and $\mathcal M(H,w)$ uses the constant matrix $H_j$ in the $j$th joint moment law, then

$$
\begin{aligned}
\frac{S(p;\mathcal M(H,w))}{\det(M_*)}
&=\sum_{j=1}^n p_j\|m_j\|^2\\
&\quad+\sum_{j=1}^n p_j\mathbb E\!\left[\left\langle (I-H_jM_*^{-1}H_j)(w_j-m_j),w_j-m_j\right\rangle\right]\\
&\quad-\left\|M_*^{-1/2}\sum_{j=1}^n p_jH_jm_j\right\|^2,
\end{aligned}
$$

where $I$ is the identity matrix on $\mathbb R^d$.

## Depends on

- [Moment polynomial for the determinant-weighted Gaussian variance](determinant-weighted-gaussian-variance-moment-polynomial.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 4, Lemma 4.4, pp. 282–284, (38). [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
