# Identifiability of the grid-interpolated random-effect covariance

Let $t_1 < \dots < t_k$ be grid times. For individuals $i = 1, \dots, n$, individual $i$ has $m_i$ measurements, the $a$-th at a time $t_{ia}$ in an interval $[t_r, t_{r+1}]$ of adjacent grid times (an endpoint is allowed). Row $a$ of the $m_i \times k$ matrix $p_i$ is the linear interpolation row

$$p_{ia} = \left(0_{r-1}^\top,\ \frac{t_{r+1} - t_{ia}}{t_{r+1}-t_r},\ \frac{t_{ia} - t_r}{t_{r+1} - t_r},\ 0_{k-r-1}^\top\right),$$

with $u$-th entry $a_{iau}$, and $P = \operatorname{diag}(p_1, \dots, p_n)$, with $N = \sum_i m_i$ rows. For a $k \times k$ matrix $D$ and a real $\sigma^2$, the observed covariance of individual $i$ is $p_i D p_i^\top + \sigma^2 I_{m_i}$. The covariance parameters are **identifiable** when, for all positive semidefinite $D, \hat D$ and all $\sigma^2, \hat\sigma^2 \ge 0$, equal observed covariances for every individual imply $D = \hat D$ and $\sigma^2 = \hat\sigma^2$.

Let $A$ be the matrix with one row for each individual $i$ and unordered pair $\{a, b\}$ of its measurements, $\tfrac12 \sum_i m_i(m_i + 1)$ rows in all, and one column for each upper-triangular position $(u, v)$, $u \le v$, of a $k \times k$ matrix and one more column, $\tfrac12 k(k+1) + 1$ columns in all. Its entry in the row of $(i, \{a, b\})$ is $a_{iau}a_{ibu}$ in the column of $(u, u)$, $a_{iau}a_{ibv} + a_{iav}a_{ibu}$ in the column of $(u, v)$ with $u < v$, and, in the last column, $1$ if $a = b$ and $0$ otherwise.

**Theorem.**

1. For all symmetric $k \times k$ matrices $D, \hat D$ and reals $\sigma^2, \hat\sigma^2$, with $\tilde D = D - \hat D$ and $\tilde\sigma^2 = \sigma^2 - \hat\sigma^2$, the equation $P\,(I_n \otimes \tilde D)\,P^\top + \tilde\sigma^2 I_N = 0$ holds if and only if $AX = 0$, where $X$ has the entry $\tilde d_{uv}$ in the coordinate of $(u, v)$ and $\tilde\sigma^2$ in the last coordinate.
2. The covariance parameters are identifiable if and only if $\operatorname{rank}(A) = \tfrac12 k(k+1) + 1$.

## Remarks

The source's claims beyond the statement above. Chung and Cho state the model as "Given $\gamma$, $\lambda$, and $x_i$, we consider the following mixed model: (1) $y_i=\mu_i+x_i\Gamma\beta+p_i\nu_i+e_i$ $(i=1,\dots,n)$, where $y_i=(y_{i1},\dots,y_{in_i})^T$ is an $n_i\times 1$ phenotype vector of individual $i$; $\mu_i=\mu 1_{n_i}$ is an $n_i\times 1$ overall mean vector; $\Gamma$ is a diagonal matrix with upper diagonal elements $1_q$ (i.e., the model always contains all non-genetic covariates) and lower diagonal elements $\gamma$; $\beta=(\beta_t^T,\beta_g^T,\beta_{gg}^T,\beta_{gt}^T)^T$ is a vector of genetic effects, time/environmental effects, epistatic effects, and SNP-time/environment interactions; and $e_i$ is an $n_i\times 1$ vector of random errors with $e_i\sim N(0,\sigma^2 I_{n_i})$", with "$\nu_i$ as a $k\times 1$ vector of random effects at the grid time points with $\nu_i\sim N(0,D)$ where $D$ is a $k\times k$ covariance matrix" ("Bayesian mixed models"). For Bayesian estimation, "This leads to the decomposition $D=\Delta\Psi\Psi^T\Delta$, and thus we reparametrize model (1) as (2) $y_i=\mu_i+x_i\Gamma\beta+p_i\Delta\Psi b_i+e_i$" ("Re-parameterized model"). Their toy example: "Suppose the phenotypes of all individuals are observed exactly on the 3 grid points. Then $p_i=I_3$ […] The rank of $A$ is $\tfrac12 3(3+1)=6$. Therefore, $PDP^T+\sigma^2 I_N$ is non-identifiable. If we have one additional individual who has one phenotype measured not on any of the grid points, the model becomes identifiable since the rank of $A$ now increases to 7. If we do not have any additional individuals, we can avoid the identifiability issue simply by setting $\sigma^2=0$ and modeling $D$ directly." ("Model identifiability", the toy example after Theorem 1)

## Sources

- W. Chung and Y. Cho, *Bayesian mixed models for longitudinal genetic data: theory, concepts, and simulation studies*, Genomics & Informatics 20(1) (2022), e8, Eqs. (1)–(2) ("Bayesian mixed models", "Re-parameterized model"), Lemma 1, Theorem 1 and the toy example after it ("Model identifiability"). <https://doi.org/10.5808/gi.21080> (PMCID: PMC9001998)
