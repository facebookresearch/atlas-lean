# Sargent-Wallace unpleasant monetarist arithmetic

If fiscal deficits are set independently and the real interest rate exceeds the growth rate, tighter money now raises bond financing and forces faster money growth and higher inflation later, once debt must be stabilized by seigniorage.

**Setting.** Real per-capita debt evolves as $b_t=(R/n)\,b_{t-1}+d-s_t$ with gross real rate $R$, gross population growth $n$, $R>n>0$, and fixed primary deficit $d$. Real balances per capita are constant at $h>0$ (quantity theory), so with gross money growth $\theta_t$, seigniorage is $s_t=h(1-1/\theta_t)$ and gross inflation is $\theta_t/n$. Money growth is $\theta_1$ for $t=1,\dots,T$, where $T\ge1$; from $T+1$ on, debt is held at $b_T$ and money growth $\theta^*$ finances the rest.

**Theorem (Sargent and Wallace 1981).** One has

$$
b_T=\left(\frac{R}{n}\right)^Tb_0+\sum_{t=1}^{T}\left(\frac{R}{n}\right)^{T-t}\left(d-h\left(1-\frac{1}{\theta_1}\right)\right),\qquad \theta^*=\left(1-\frac{d+(R/n-1)b_T}{h}\right)^{-1},
$$

whenever $0\le d+(R/n-1)b_T<h$. Then $b_T$ is strictly decreasing in $\theta_1$ and $\theta^*$ strictly increasing in $b_T$: a lower $\theta_1$ (tighter money before $T$) implies strictly higher money growth and inflation after $T$.

**Remark.** When money demand falls with expected inflation, the higher future inflation feeds back into current money demand, and for some parameters tighter money raises inflation in every period before $T$ as well.

## Depends on

None.

## Proof depends on

None.

## Sources

- Thomas J. Sargent and Neil Wallace, Some unpleasant monetarist arithmetic, Federal Reserve Bank of Minneapolis Quarterly Review 5(3), 1-17, 1981: [doi:10.21034/qr.531](https://doi.org/10.21034/qr.531)
