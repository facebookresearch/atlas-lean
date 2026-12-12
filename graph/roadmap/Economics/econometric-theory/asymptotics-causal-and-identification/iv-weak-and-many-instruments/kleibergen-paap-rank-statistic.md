# Kleibergen-Paap generalized reduced-rank statistic

For any asymptotically normal estimator of a matrix, a statistic built from its singular value decomposition tests a hypothesized rank with a chi-square limit, robust to heteroskedasticity and autocorrelation, and reduces to the Cragg–Donald-type statistic under homoskedasticity.

**Setting.** Let $\Theta\in\mathbb R^{k\times m}$, $k\ge m$, and let $\hat\Theta$ satisfy $\sqrt n\operatorname{vec}(\hat\Theta-\Theta)\xrightarrow{d}N(0,V)$ with $V$ positive definite and $\hat V\xrightarrow{p}V$. For nonsingular normalizing matrices $G\in\mathbb R^{k\times k}$ and $F\in\mathbb R^{m\times m}$ put $\hat\Theta^*=G\hat\Theta F'$ with singular value decomposition $\hat\Theta^*=USW'$. For $0\le q<m$ partition $U$ and $W$ after the first $q$ columns and rows, with lower-right blocks $U_{22}\in\mathbb R^{(k-q)\times(k-q)}$ and $W_{22}\in\mathbb R^{(m-q)\times(m-q)}$, nonsingular almost surely. Define

$$
A_{q\perp}=\begin{pmatrix}U_{12}\\ U_{22}\end{pmatrix}U_{22}^{-1}(U_{22}U_{22}')^{1/2},\qquad B_{q\perp}=(W_{22}W_{22}')^{1/2}(W_{22}')^{-1}\begin{pmatrix}W_{12}'&W_{22}'\end{pmatrix},
$$

$\hat\Lambda_q=A_{q\perp}'\hat\Theta^*B_{q\perp}'$ and $\hat\Omega_q=(B_{q\perp}\otimes A_{q\perp}')(F\otimes G)\hat V(F\otimes G)'(B_{q\perp}\otimes A_{q\perp}')'$.

**Theorem (Kleibergen and Paap 2006).** Under $H_0:\operatorname{rank}(\Theta)=q$, if the probability limit of $\hat\Omega_q$ is nonsingular,

$$
\mathrm{rk}(q)=n\operatorname{vec}(\hat\Lambda_q)'\hat\Omega_q^{-1}\operatorname{vec}(\hat\Lambda_q)\xrightarrow{d}\chi^2_{(k-q)(m-q)},
$$

and $\mathrm{rk}(q)\to\infty$ in probability when $\operatorname{rank}(\Theta)>q$. If $V=(F'F)^{-1}\otimes(G'G)^{-1}$, as under conditional homoskedasticity with suitable $F,G$, then $\hat\Omega_q$ tends to the identity and $\mathrm{rk}(q)$ is asymptotically $n$ times the sum of the $m-q$ smallest squared singular values of $\hat\Theta^*$, the Cragg–Donald-type statistic.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Kleibergen, R. Paap (2006). [Generalized reduced rank tests using the singular value decomposition](https://doi.org/10.1016/j.jeconom.2005.02.011). *Journal of Econometrics* 133, 97-126.
