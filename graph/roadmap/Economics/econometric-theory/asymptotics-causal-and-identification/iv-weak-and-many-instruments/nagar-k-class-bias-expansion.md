# Nagar bias and moment-matrix expansion of k-class estimators

Expanding k-class estimators in powers of the inverse square root of the sample size gives a bias of order one over the sample size proportional to the degree of overidentification minus one minus the k-class correction, so Nagar's choice of k removes it.

**Setting.** Consider $y=Y\beta+X\gamma+u$ in a complete linear system with $T$ observations, $Y\in\mathbb R^{T\times g}$ endogenous, $L$ excluded exogenous instruments, nonstochastic exogenous variables with $\bar Z'\bar Z/T$ converging to a positive definite limit, reduced-form errors i.i.d. normal with mean zero, and first-stage coefficients of full column rank. After partialling out $X$ write $Y=Z\Pi+V$, $\sigma_{Vu}=E[V_tu_t]\in\mathbb R^g$ and $Q=(\Pi'Z'Z\Pi)^{-1}$. Consider $k=1+\kappa/T$ with $\kappa$ fixed, and let $\ell=L-g\ge0$ be the degree of overidentification.

**Theorem (Nagar 1959).** The expansion of $\hat\beta(k)-\beta$ in powers of $T^{-1/2}$ has mean

$$
E\bigl[\text{terms of orders }T^{-1/2}\text{ and }T^{-1}\text{ in }\hat\beta(k)-\beta\bigr]=(\ell-1-\kappa)\,Q\,\sigma_{Vu}+o(T^{-1}).
$$

Hence the bias of two-stage least squares ($\kappa=0$) is $(\ell-1)Q\sigma_{Vu}$ to this order, it vanishes when $\ell=1$, and the k-class estimator with $\kappa=\ell-1$, Nagar's estimator, is unbiased to order $T^{-1}$. The same expansion gives the moment matrix of $\hat\beta(k)$ to order $T^{-2}$.

**Remark.** These are moments of the approximating expansion: exact moments of two-stage least squares exist only up to order $\ell$, and LIML has no finite moments.

## Expansion

- Write $\hat\beta(k)-\beta$ as a ratio of quadratic forms in the Gaussian errors and expand it in powers of $T^{-1/2}$ around $Q\Pi'Z'u$.
- Collect terms up to order $T^{-1}$ and compute their expectations using normal moments, noting $E[V'P_Zu]=L\sigma_{Vu}$ and $E[V'M_{\bar Z}u]=(T-r-L)\sigma_{Vu}$.
- Combine these with the k-class weighting to obtain the factor $\ell-1-\kappa$.
- Continue the expansion to order $T^{-2}$ for the second-moment matrix.

## Depends on

- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)

## Proof depends on

None.

## Sources

- A. L. Nagar (1959). [The Bias and Moment Matrix of the General k-Class Estimators of the Parameters in Simultaneous Equations](https://doi.org/10.2307/1909352). *Econometrica* 27, 575.
