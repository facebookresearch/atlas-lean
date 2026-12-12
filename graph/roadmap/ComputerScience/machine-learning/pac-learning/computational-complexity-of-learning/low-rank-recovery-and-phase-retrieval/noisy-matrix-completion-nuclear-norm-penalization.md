# Optimal rates for noisy low-rank matrix completion by nuclear-norm penalization

In trace regression with uniform sampling, the nuclear-norm penalized estimator attains Frobenius error of order $r M\log M/n$ for rank-$r$ matrices, which is minimax optimal up to the logarithm.

Let $A_0 \in \mathbb{R}^{m_1 \times m_2}$ with $\max_{i,j}|a_0(i,j)| \le a$, and write $M = \max(m_1, m_2)$ and $m = m_1 + m_2$. Observe $n$ i.i.d. pairs $(X_i, Y_i)$ with $X_i$ uniform on the matrix units $e_j(m_1)e_k(m_2)^\top$ and $Y_i = \langle X_i, A_0\rangle + \xi_i$, where the noise variables $\xi_i$ are independent of $X_i$ (design-independent noise), with $\mathbb{E}\xi_i = 0$, and satisfy $\max_i\mathbb{E}\exp(|\xi_i|^\alpha/\sigma^\alpha) < \tilde c$ and $\mathbb{E}\xi_i^2 \ge c_1\sigma^2$ for constants $\sigma, c_1 > 0$, $\alpha \ge 1$ and $\tilde c$. Using the known sampling law $\Pi$ (so $\|A\|^2_{L_2(\Pi)} = \|A\|_F^2/(m_1m_2)$), the estimator is

$$
\hat A_\lambda = \arg\min_{A \in \mathbb{R}^{m_1 \times m_2}}\Big( \|A\|^2_{L_2(\Pi)} - \Big\langle \frac2n\sum_{i=1}^{n}Y_iX_i, A\Big\rangle + \lambda\|A\|_* \Big),
$$

which equals soft thresholding of the singular values of $\bar X = \frac{m_1m_2}{n}\sum_iY_iX_i$ at level $\lambda m_1m_2/2$.

**Theorem (Koltchinskii-Lounici-Tsybakov).** There is $C_* > 0$ depending only on $\alpha, c_1, \tilde c$ such that if $\lambda = C_*(\sigma \vee a)\sqrt{\log m/((m_1 \wedge m_2)n)}$ and $n > (m_1 \wedge m_2)\log^{1 + 2/\alpha}(m)$, then with probability at least $1 - 3/m$,

$$
\frac{\|\hat A_\lambda - A_0\|_F^2}{m_1m_2} \le \min_{A}\Big( \frac{\|A - A_0\|_F^2}{m_1m_2} + \tau^{2}\operatorname{rank}(A) \Big), \qquad \tau^2 = \Big(\frac{1+\sqrt2}{2}\Big)^2C_*^2(\sigma \vee a)^2\frac{M\log m}{n},
$$

in particular $\|\hat A_\lambda - A_0\|_F^2/(m_1m_2) \le \tau^2\operatorname{rank}(A_0)$. Conversely, if $1 \le r \le \min(m_1, m_2)$, $Mr \le n$ and the noise is $N(0, \sigma^2)$ conditionally on $X_i$, there are absolute constants $\beta \in (0,1)$ and $c > 0$ with $\inf_{\hat A}\sup_{A_0}\Pr_{A_0}\big(\|\hat A - A_0\|_F^2/(m_1m_2) > c(\sigma \wedge a)^2Mr/n\big) \ge \beta$, the supremum over matrices of rank at most $r$ with entries bounded by $a$.

## Expansion

Expanding the square shows that the objective equals $\frac{1}{m_1m_2}\|A - \bar X\|_F^2 + \lambda\|A\|_*$ up to a constant, whose minimizer soft-thresholds the singular values of $\bar X$. A deterministic oracle inequality holds whenever $\lambda$ is at least twice the operator norm of $\frac1n\sum_i(Y_iX_i - \mathbb{E}Y_iX_i)$, and a matrix Bernstein inequality for sub-exponential summands shows that the stated $\lambda$ satisfies this with probability at least $1 - 3/m$ in the stated sample-size range. The lower bound uses a packing of low-rank matrices with bounded entries and Fano's method. A good expansion adds pages for the soft-thresholding identity and the operator-norm deviation bound.

## Depends on

- [Nuclear norm](../../../../../Analysis/approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)
- [Near-optimal exact matrix completion via the golfing scheme](matrix-completion-golfing-scheme.md)

## Proof depends on

- [Duality of the spectral and nuclear norms](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md)
- [Matrix Bernstein inequality, Hermitian case](../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md)
- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Sources

- Vladimir Koltchinskii, Karim Lounici, Alexandre B. Tsybakov, *Nuclear-norm penalization and optimal rates for noisy low-rank matrix completion*, Annals of Statistics 39(5) (2011), estimator (1.5)-(1.6), Theorem 3 with Corollary 2(i), and Theorem 6. <https://doi.org/10.1214/11-aos894>
