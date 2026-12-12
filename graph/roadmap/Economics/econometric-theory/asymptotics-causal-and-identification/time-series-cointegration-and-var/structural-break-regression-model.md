# Linear regression with unknown structural break dates

A linear regression with structural breaks lets the coefficient vector shift at a finite number of unknown dates, located at fixed fractions of the sample and separated by a minimal trimming fraction; stability is the null of equal coefficients across regimes.

**Setting.** Observe $(y_t,x_t)$, $t=1,\dots,T$, with $x_t\in\mathbb{R}^q$, and fix $m\ge 1$ and a trimming $\epsilon\in(0,1)$ with $(m+1)\epsilon\le 1$.

**Definition (break model).** With $T_0=0$ and $T_{m+1}=T$,

$$
y_t=x_t^\top\delta_j+u_t,\qquad T_{j-1}<t\le T_j,\quad j=1,\dots,m+1,
$$

where $T_j=\lfloor\lambda_jT\rfloor$ and the break fractions lie in

$$
\Lambda_\epsilon=\{(\lambda_1,\dots,\lambda_m):\lambda_j-\lambda_{j-1}\ge\epsilon,\ j=1,\dots,m+1,\ \lambda_0=0,\ \lambda_{m+1}=1\}.
$$

True breaks require $\delta_j\neq\delta_{j+1}$. In the partial-change version $y_t=z_t^\top\beta+x_t^\top\delta_j+u_t$ only $\delta$ shifts.

**Definition (stability and least squares).** The stability null is $\delta_1=\dots=\delta_{m+1}$. The least-squares break estimator minimizes the total sum of squared residuals $S_T(T_1,\dots,T_m)$ over partitions with $T_j-T_{j-1}\ge h$, $h=\lfloor\epsilon T\rfloor\ge q$, so every segment regression is defined.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bai and P. Perron (1998), [Estimating and Testing Linear Models with Multiple Structural Changes](https://doi.org/10.2307/2998540), Econometrica 66(1), 47-78.
