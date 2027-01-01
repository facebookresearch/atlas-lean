# Merton credit spread comparative statics

For fixed time to maturity, in the Merton structural model the yield spread of zero-coupon corporate debt depends only on quasi-leverage and total variance, rises with both, and the debt value falls as firm volatility rises.

**Setting.** Under the pricing measure firm value follows $dV_t=rV_t\,dt+\sigma V_t\,dW_t$ with $r\ge 0$, $\sigma>0$ and no payouts. Zero-coupon debt with face value $B>0$ matures at $T$; let $\tau=T-t>0$, quasi-leverage $d=Be^{-r\tau}/V\in(0,\infty)$ and total variance $s=\sigma^2\tau$. Let $N$ be the standard normal distribution function and

$$
h_1=\frac{\log d-s/2}{\sqrt{s}},\qquad h_2=\frac{-\log d-s/2}{\sqrt{s}}.
$$

**Theorem (Merton 1974).** The debt value is $D=Be^{-r\tau}\big[N(h_2)+d^{-1}N(h_1)\big]$, and the yield spread $\mathcal{R}-r=\tau^{-1}H(d,s)$ with

$$
H(d,s)=-\log\big[N(h_2)+d^{-1}N(h_1)\big].
$$

$H$ depends only on $(d,s)$ and satisfies $\partial H/\partial d>0$ and $\partial H/\partial s>0$; hence for fixed $\tau$ the spread is strictly increasing in leverage and in volatility. Moreover $D$ is strictly decreasing in $\sigma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [R. C. Merton, On the Pricing of Corporate Debt: The Risk Structure of Interest Rates, Journal of Finance 29 (1974)](https://doi.org/10.1111/j.1540-6261.1974.tb03058.x)
