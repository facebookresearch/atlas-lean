# Alvarez-Jermann bound on the permanent SDF component

The share of stochastic discount factor entropy due to its permanent, martingale component is bounded below by the minimum of $1$ and one minus the ratio of the long-bond term premium to the expected log excess return of any asset for which this return is positive, so low long-bond premia imply a highly persistent pricing kernel.

**Setting.** In a stationary discrete-time economy let $M_t>0$ be the [stochastic discount factor](stochastic-discount-factor.md) process and $P_{t,k}$ the price at $t$ of a zero-coupon bond paying $1$ at $t+k$. Assume there is $\beta>0$ such that $M^P_t=(M_t/M_0)\lim_{U\to\infty}P_{t,U-t}/P_{0,U}$ (normalizing the permanent component to $M^P_0=1$ and assuming the long-bond limit exists) exists, is strictly positive and is a martingale, so $M_t=M^P_tM^T_t$ with transitory component $M^T_{t+1}/M^T_t=1/R^\infty_{t+1}$, where $R^\infty_{t+1}=\lim_kP_{t+1,k-1}/P_{t,k}$ is the gross return on the infinite-maturity bond. Let $R^f_{t+1}=1/P_{t,1}$. For a positive random variable $Y$ realized at $t+1$, with finite moments, define the expected conditional entropy $L(Y)=E\big[\log E_t[Y]-\log Y\big]\ge0$. Let $R_{t+1}$ be any gross return with $E[\log R_{t+1}]>E[\log R^f_{t+1}]$ and assume all moments below are finite.

**Theorem (Alvarez and Jermann 2005).** One has $L(M_{t+1}/M_t)>0$ and

$$
\frac{L(M^P_{t+1}/M^P_t)}{L(M_{t+1}/M_t)}\ge\min\Big\{1,\ 1-\frac{E[\log R^\infty_{t+1}]-E[\log R^f_{t+1}]}{E[\log R_{t+1}]-E[\log R^f_{t+1}]}\Big\}.
$$

## Expansion

- Entropy bound: from $E_t[(M_{t+1}/M_t)R_{t+1}]=1$ and conditional Jensen, $L(M_{t+1}/M_t)\ge E[\log R_{t+1}]-E[\log R^f_{t+1}]>0$, since $E_t[M_{t+1}/M_t]=1/R^f_{t+1}$.
- Decompose $\log(M_{t+1}/M_t)=\log(M^P_{t+1}/M^P_t)-\log R^\infty_{t+1}$ and use $E_t[M^P_{t+1}/M^P_t]=1$ to show $L(M_{t+1}/M_t)-L(M^P_{t+1}/M^P_t)=E[\log R^\infty_{t+1}]-E[\log R^f_{t+1}]$. The unconditional entropy $\log E[Y]-E[\log Y]$ does not give this when the short rate is random, and the bound can then fail.
- Divide by $L(M_{t+1}/M_t)$ and combine with the entropy bound to obtain the stated lower bound.

## Depends on

- [Stochastic discount factor](stochastic-discount-factor.md)
- [Long-term factorization of the SDF via Perron-Frobenius](hansen-scheinkman-long-term-factorization.md)

## Proof depends on

- [Long-term factorization of the SDF via Perron-Frobenius](hansen-scheinkman-long-term-factorization.md)

## Sources

- [Alvarez and Jermann, Using asset prices to measure the persistence of the marginal utility of wealth (2005)](https://doi.org/10.1111/j.1468-0262.2005.00643.x)
