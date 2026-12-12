# Gerber-Shiu discounted penalty function in the classical model

The expected discounted penalty at ruin, which jointly encodes ruin time, surplus before ruin and deficit at ruin, satisfies a defective renewal equation whose kernel is built from the claim law tilted at the Lundberg root.

**Setting.** In the classical risk model the surplus is $U_t=u+ct-\sum_{i=1}^{N_t}X_i$ with initial capital $u\ge 0$, a Poisson process $N$ of rate $\lambda>0$, and i.i.d. claims $X_i>0$ independent of $N$ with distribution function $F$ and mean $\mu\in(0,\infty)$. The premium rate is $c=(1+\theta)\lambda\mu$ with safety loading $\theta>0$. The ruin probability is $\psi(u)=P(\inf_{t\ge 0}U_t<0)$, and $F_I$ is the integrated-tail distribution of $F$.

Let $\delta\ge 0$ be a force of interest, $T$ the time of ruin, and $w:[0,\infty)^2\to[0,\infty)$ a bounded measurable penalty. Define

$$
\phi(u)=E\big[e^{-\delta T}w(U_{T-},|U_T|)\mathbf{1}\{T<\infty\}\mid U_0=u\big].
$$

Let $\rho\ge 0$ be the nonnegative root of Lundberg's equation $cs-(\lambda+\delta)+\lambda\int_0^\infty e^{-sx}\,dF(x)=0$; then $\rho>0$ if $\delta>0$ and $\rho=0$ if $\delta=0$.

**Theorem (Gerber and Shiu 1998).** With $g(y)=\frac{\lambda}{c}\int_y^\infty e^{-\rho(x-y)}\,dF(x)$ and $\omega(y)=\int_y^\infty w(y,x-y)\,dF(x)$,

$$
\phi(u)=\int_0^u\phi(u-y)\,g(y)\,dy+\frac{\lambda}{c}\int_u^\infty e^{-\rho(y-u)}\,\omega(y)\,dy,\qquad u\ge 0,
$$

and $\int_0^\infty g(y)\,dy<1$, so the renewal equation is defective. For $\delta=0$ and $w\equiv 1$ it reduces to the ruin equation with kernel $\frac{1}{1+\theta}\,dF_I$.

## Expansion

- Condition on the first claim to obtain an integro-differential equation for $\phi$.
- Take Laplace transforms and use that $\rho$ annihilates the singular factor $cs-(\lambda+\delta)+\lambda\hat f(s)$ at $s=\rho$.
- Invert to obtain the renewal form with the Dickson–Hipp operator $T_\rho$, and check that the kernel mass is $\frac{\lambda}{c}\frac{1-\hat f(\rho)}{\rho}<1$ for $\rho>0$ and $\frac{1}{1+\theta}$ for $\rho=0$.

## Depends on

- [Ladder-height (integrated-tail) distribution](ladder-height-distribution.md)

## Proof depends on

None.

## Sources

- [H. U. Gerber, E. S. W. Shiu, On the Time Value of Ruin, North American Actuarial Journal 2 (1998) 48–72](https://doi.org/10.1080/10920277.1998.10595671)
