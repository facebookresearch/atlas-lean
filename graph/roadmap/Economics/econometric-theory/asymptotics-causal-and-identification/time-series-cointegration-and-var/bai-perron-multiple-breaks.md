# Bai-Perron estimation and testing of multiple structural changes

Least-squares estimates of several break fractions in a linear regression are consistent with break dates within bounded distance of the truth, regime coefficients are root-T normal, and sup-F tests for the number of breaks have nuisance-free limits.

**Setting.** Use the structural break regression with $m$ true breaks, fixed nonzero shifts $\delta_j-\delta_{j+1}$, true fractions in $\Lambda_\epsilon$, and regressors and errors satisfying the assumptions of Bai and Perron (1998), including $T^{-1}\sum_{t=T_{j-1}+1}^{T_{j-1}+\lfloor rT\rfloor}x_tx_t^\top\to rQ_j$ with $Q_j$ positive definite. For the tests, errors are martingale differences with constant conditional variance and $q$ coefficients change.

**Theorem (Bai and Perron 1998).** (i) $\hat T_j-T_j^0=O_p(1)$, so $\hat\lambda_j-\lambda_j^0=O_p(T^{-1})$. (ii) $\sqrt{T}(\hat\delta-\delta^0)$ has the same normal limit as with known break dates. (iii) Under no break, with $\lambda_{k+1}=1$,

$$
\sup_{\Lambda_\epsilon}F_T(k;q)\Rightarrow\sup_{(\lambda_1,\dots,\lambda_k)\in\Lambda_\epsilon}\frac{1}{kq}\sum_{i=1}^k\frac{\lVert\lambda_iW_q(\lambda_{i+1})-\lambda_{i+1}W_q(\lambda_i)\rVert^2}{\lambda_i\lambda_{i+1}(\lambda_{i+1}-\lambda_i)},
$$

with $W_q$ a $q$-dimensional standard Brownian motion. (iv) The tests of $\ell$ versus $\ell+1$ breaks and the double-maximum tests have nuisance-free limits, and the sequential procedure with significance levels tending to zero at a suitable rate selects the true number of breaks with probability tending to one.

## Depends on

- [Linear regression with unknown structural break dates](structural-break-regression-model.md)

## Proof depends on

- [Andrews sup-Wald test for a break at an unknown date](andrews-sup-wald-break-test.md)

## Expansion

- Show the global least-squares minimizer cannot miss a true break by a positive fraction, giving consistency of break fractions.
- Refine to $O_p(1)$ errors in break dates by comparing local sums of squared residuals.
- Derive test limits from partial-sum processes, reducing to the single-break case for $k=1$.

## Sources

- J. Bai and P. Perron (1998), [Estimating and Testing Linear Models with Multiple Structural Changes](https://doi.org/10.2307/2998540), Econometrica 66(1), 47-78.
