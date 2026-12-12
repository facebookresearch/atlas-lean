# Taylor staggered contracts persistence

With two-period overlapping nominal contracts set on expected prices and output, the stable rational expectations solution makes contract wages autoregressive, so a money shock moves output for every later period, far beyond the two-period contract length.

**Setting.** Log contract wage $x_t$ set at $t$ for periods $t,t+1$; log price $p_t=\frac{1}{2}(x_t+x_{t-1})$; output $y_t=m_t-p_t$; money $m_t=m_{t-1}+u_t$ with i.i.d. mean-zero innovations of finite variance, $\mathbb{E}_t$ being the expectation given the innovations up to $t$ and the initial conditions; and, with $\gamma\in(0,1)$,

$$
x_t=\frac{1}{2}\left(p_t+\mathbb{E}_tp_{t+1}\right)+\frac{\gamma}{2}\left(y_t+\mathbb{E}_ty_{t+1}\right).
$$

**Theorem (Taylor 1980).** Let $a=\frac{1-\sqrt{\gamma}}{1+\sqrt{\gamma}}\in(0,1)$. Given fixed square-integrable initial conditions, the unique solution with $\sup_t\mathbb E|x_t-m_t|^2<\infty$ is $x_t=a\,x_{t-1}+(1-a)\,m_t$, and when the lag $x_{t-1}$ obeys this rule as well, output satisfies

$$
y_t=a\,y_{t-1}+\frac{1+a}{2}\,u_t ,
$$

so the response of $y_{t+j}$ to $u_t$ is $\frac{1+a}{2}a^j\neq0$ for all $j\ge0$.

**Proof sketch.** Substitution gives $x_t=c\left(x_{t-1}+\mathbb{E}_tx_{t+1}\right)+\frac{2\gamma}{1+\gamma}m_t$ with $c=\frac{1-\gamma}{2(1+\gamma)}$; the characteristic equation $c\lambda^2-\lambda+c=0$ has roots $a$ and $1/a$, and the stable root gives the solution. With $e_t=m_t-x_t$, $e_t=a(e_{t-1}+u_t)$ and $y_t=\frac{1}{2}(e_t+e_{t-1}+u_t)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- John B. Taylor, Aggregate dynamics and staggered contracts, Journal of Political Economy 88(1), 1-23, 1980: [doi:10.1086/260845](https://doi.org/10.1086/260845)
