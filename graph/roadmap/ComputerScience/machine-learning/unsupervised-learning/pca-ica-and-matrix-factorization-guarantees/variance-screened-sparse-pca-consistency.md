# Johnstone–Lu consistency of variance-screened sparse PCA

**Theorem (Johnstone–Lu, §3.2, Theorem 2).** Let $(p_n)_{n\ge 1}$ be a sequence of positive integers, and realize the models for all $n\ge 1$ on a common probability space. In the model indexed by $n$, observe $x_i=v_i\rho_n+\sigma z_i$ for $i=1,\ldots,n$, where $\rho_n\in\mathbb R^{p_n}$ is deterministic and $\sigma>0$ is fixed and known. Within that model, the $v_i\sim N(0,1)$ and $z_i\sim N(0,I_{p_n})$ are mutually independent, with $I_{p_n}$ the $p_n$-dimensional identity matrix. Fix an orthonormal basis $(e_{n,\nu})_{\nu=1}^{p_n}$ of $\mathbb R^{p_n}$ and write $x_{i\nu}=\langle x_i,e_{n,\nu}\rangle$ and $\rho_{n,\nu}=\langle\rho_n,e_{n,\nu}\rangle$ for the coordinates in that basis. All limits are as $n\to\infty$. Assume

$$
\frac{\log(\max\{n,p_n\})}{n}\longrightarrow 0,
\qquad \|\rho_n\|_2\longrightarrow r>0.
$$

Suppose that there are constants $0<q<2$ and $C>0$, independent of $n$, such that $|\rho_n|_{(j)}\le Cj^{-1/q}$ for every $n$ and every $1\le j\le p_n$, where $|\rho_n|_{(j)}$ is the $j$th largest of the values $|\rho_{n,\nu}|$. Fix $\alpha>12$ and select the coordinates

$$
\widehat I_n=\left\{\nu\in\{1,\ldots,p_n\}:\ \frac1n\sum_{i=1}^n x_{i\nu}^2\ge \sigma^2(1+\alpha_n)\right\},
\qquad \alpha_n=\alpha\sqrt{\frac{\log(\max\{n,p_n\})}{n}}.
$$

If $\widehat I_n\ne\varnothing$, let $(a_{n,\nu})_{\nu\in\widehat I_n}$ be a unit leading eigenvector of the reduced sample covariance matrix

$$
\left(\frac1n\sum_{i=1}^n x_{i\nu}x_{i\nu'}\right)_{\nu,\nu'\in\widehat I_n}.
$$

Set $\widehat u_n=\sum_{\nu\in\widehat I_n}a_{n,\nu}e_{n,\nu}$, so that its coordinates outside $\widehat I_n$ are zero. If $\widehat I_n=\varnothing$, set $\widehat u_n=0$. Then the estimated direction is consistent up to sign: almost surely,

$$
\frac{|\langle\widehat u_n,\rho_n\rangle|}{\|\rho_n\|_2}\longrightarrow 1.
$$

The ratio is defined for all sufficiently large $n$ because $\|\rho_n\|_2\to r>0$. The limit also implies that $\widehat I_n$ is almost surely nonempty for all sufficiently large $n$, since the ratio is zero whenever the selected set is empty and the denominator is positive.

## Proof depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Coordinate sample variance law in the single-spike model](single-spike-coordinate-sample-variance-law.md)

## Sources

- I. M. Johnstone and A. Y. Lu, *On consistency and sparsity for principal components analysis in high dimensions*, Journal of the American Statistical Association 104(486) (2009), §3.1, equation (9), and §3.2, equations (10)–(11) and Theorem 2. <https://doi.org/10.1198/jasa.2009.0121>
