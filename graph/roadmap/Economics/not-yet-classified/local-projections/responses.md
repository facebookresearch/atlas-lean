# Impulse response sequences for a given `Setup`

For every integer date $t$, let $H'_t$
be the closed linear span in $L^2$ of the constant $1$, the entries of $r_t$ and all entries
of $w_s$ for $s < t$. For each horizon $h ≥ 0$, let $p_{h,t}$ be the orthogonal projection
of $y_{t+h}$ onto the closed span of $H'_t$ and $x_t$. At every $t$, the LP response $β_h$
is the unique real $b$ such that $p_{h,t} - b x_t ∈ H'_t$.

For each $h$ there are coefficients $a_h$, $γ_h$ and $(δ_{h,k})_{k ≥ 1}$, common to all dates,
such that $p_{h,t} = a_h + β_h x_t + γ_h' r_t + \sum_{k ≥ 1} δ_{h,k}' w_{t-k}$, with the sum
converging in $L^2$ in increasing lag order. The recursive VAR response is $θ_h = (C_h B)_{y,x}$,
where $C_h$ is the coefficient at lag $h$ of the inverse lag polynomial and $B$ is the lower
Cholesky factor of the innovation covariance with positive diagonal.

## Sources

- [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and footnotes 9 and 11)](<https://doi.org/10.3982/ECTA17813>) (not read; unverified).
