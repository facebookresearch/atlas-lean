# Tobin effect of inflation on capital

In a Solow growth model where money and capital are alternative stores of value and saving is a fixed share of disposable income including real-balance accumulation, faster money growth lowers the desired balance-to-capital ratio and raises the steady-state capital-labor ratio.

**Setting.** Labor grows at rate $n>0$; output per worker $f(k)$ with $f(0)=0$, $f$ strictly increasing, strictly concave, $C^1$, $f'(0^+)=\infty$, $f'(\infty)=0$; no depreciation. Saving rate $s\in(0,1)$. Nominal money grows at rate $\mu$, transfers are lump sum, and real balances per worker are $m=\lambda(\pi)k$ with $\lambda:\mathbb{R}\to(0,\infty)$ $C^1$ and $\lambda'<0$, where $\pi$ is expected (equal to actual) inflation. Disposable income is $f(k)+\frac{d}{dt}(M/P)/L$.

**Theorem (Tobin 1965).** In a steady state, $\pi=\mu-n$ and $k^*>0$ is the unique solution of

$$
\frac{f(k^*)}{k^*}=\frac{n\left(1+(1-s)\lambda(\mu-n)\right)}{s},
$$

and $dk^*/d\mu>0$.

**Proof sketch.** In steady state real balance accumulation per worker is $nm$, so $nk+nm=s\left(f(k)+nm\right)$. Substituting $m=\lambda k$ gives the display; $f(k)/k$ decreases strictly from $\infty$ to $0$, so $k^*$ is unique, and a higher $\mu$ lowers $\lambda$, lowers the right side, and raises $k^*$.

## Depends on

None.

## Proof depends on

None.

## Sources

- James Tobin, Money and economic growth, Econometrica 33(4), 671-684, 1965: [doi:10.2307/1910352](https://doi.org/10.2307/1910352)
