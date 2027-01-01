# Leading eigenspace of the sparse spiked covariance

**Lemma (Amini–Wainwright, Section 2, equation (5) and discussion following (6b)).** Let $1\le k<p$ be integers, let $\beta>0$, and let $z^*\in\mathbb R^p$ have its first $k$ entries in $\{-1/\sqrt{k},1/\sqrt{k}\}$ and all other entries zero. Let $I_k$ denote the $k\times k$ identity matrix, and let $\Gamma_{p-k}$ be a symmetric positive semidefinite $(p-k)\times(p-k)$ matrix whose largest eigenvalue is at most $1$. For the covariance matrix

$$
\Sigma_p=\beta z^*(z^*)^\top+\operatorname{diag}(I_k,\Gamma_{p-k}),
$$

the largest eigenvalue is $1+\beta$, its eigenspace is the line spanned by $z^*$, and every other eigenvalue is at most $1$.

## Sources

- A. A. Amini and M. J. Wainwright, *High-dimensional analysis of semidefinite relaxations for sparse principal components*, Annals of Statistics 37(5B) (2009), §2, equation (5) and the discussion following (6b), pp. 2881–2882. <https://doi.org/10.1214/08-AOS664>
