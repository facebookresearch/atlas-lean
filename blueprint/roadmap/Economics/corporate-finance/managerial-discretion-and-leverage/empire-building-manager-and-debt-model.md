# Empire-building manager and debt in a contingent-claims model

A state variable follows $dx_t = \mu x_t\,dt + \sigma x_t\,dZ_t$, $x_0 > 0$, with $Z$ a standard Brownian motion under the pricing measure $Q$, constants $\mu < r$, $\sigma > 0$ and riskless rate $r$. Under the incumbent manager, assets in place yield the operating profit $f_{(\delta)}(x) = \delta x - c$ with $\delta \ge 1$ and $c \ge 0$; under an alternative manager they yield $f_{(1)}(x) = x - c$. Cash flows can be reinvested: the first $I^*$ units invested per unit of time return $H > 1$ per unit, units between $I^*$ and $J > I^*$ return $L < 1$, and further units return nothing. The firm pays a perpetual debt coupon $s \ge 0$, a corporate tax rate $\tau$, and has abandonment value $A(x)$. Shareholders default at the threshold $x^l_{(\delta)}$ that maximizes equity value, and $T(y)$ is the first passage time of $x$ to $y$.

The incumbent invests up to $J$ units whenever cash allows, so firm value with coupon $s$ is

$$
v^\phi_{(\delta)}(x_0, s) = \mathbb{E}^{x_0}_Q\Bigl[\int_0^{T(x^l_{(\delta)})} e^{-rt}(1 - \tau)\bigl(f_{(\delta)}(x_t) + (H - 1)I^* + \tau s\bigr)\,dt + e^{-rT(x^l_{(\delta)})}A(x^l_{(\delta)})\Bigr] + \mathbb{E}^{x_0}_Q\Bigl[\int_0^{T(x^l_{(\delta)})} e^{-rt}(1 - \tau)(L - 1)\bigl[\min(f_{(\delta)}(x_t) - s, J) - I^*\bigr]\mathbf{1}_{f_{(\delta)}(x_t) > s + I^*}\,dt\Bigr],
$$

and $s^*_{(\delta)}$ denotes a coupon maximizing it. The manager, with constants $\varphi < 1$ and $\phi \in [(1 - L)\varphi, \varphi]$ and fixed wage $w$, values the coupon $s$ at

$$
m^\phi_{(\delta)}(x_0, s) = \varphi\,v^\phi_{(\delta)}(x_0, s) + \mathbb{E}^{x_0}_Q\Bigl[\int_0^{T(x^l_{(\delta)})} e^{-rt}(\phi I^* + w)\,dt\Bigr] + \phi\,\mathbb{E}^{x_0}_Q\Bigl[\int_0^{T(x^l_{(\delta)})} e^{-rt}\bigl[\min(f_{(\delta)}(x_t) - s, J) - I^*\bigr]\mathbf{1}_{f_{(\delta)}(x_t) > s + I^*}\,dt\Bigr],
$$

and $s^m_{(\delta)}$ denotes a coupon maximizing it. After a successful control challenge, which costs investors $C$, firm value is

$$
v^0_{(1)}(x_0, s^*_{(1)}) = \mathbb{E}^{x_0}_Q\Bigl[\int_0^{T(x^l_{(1)})} e^{-rt}(1 - \tau)\bigl(f_{(1)}(x_t) + (H - 1)I^* + \tau s^*_{(1)}\bigr)\,dt + e^{-rT(x^l_{(1)})}A(x^l_{(1)})\Bigr],
$$

where $s^*_{(1)}$ maximizes firm value under operating profit $f_{(1)}$ and $x^l_{(1)}$ is the corresponding default threshold. The source's equation (15) prints $f_{(\delta)}$ inside this integral and places the abandonment term inside it; the surrounding text defines the post-challenge firm by the operating profit $f_{(1)}$ of its equation (3), which is used here, with the abandonment term at the default time as in its equation (13). A control challenge is precluded by a coupon $s$ when $v^\phi_{(\delta)}(x_0, s) \ge v^0_{(1)}(x_0, s^*_{(1)}) - C$. When some coupon precludes a challenge, the manager selects a coupon that precludes it, preferring $s^m_{(\delta)}$ when it does.

## Depends on

No page of this wiki. The definition uses only standard objects: geometric Brownian motion, first passage times, expectation under a pricing measure and maximizers of real functions.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- E. Morellec, "Can Managerial Discretion Explain Observed Leverage Ratios?", *Review of Financial Studies* 17(1):257–294, 2004, [doi:10.1093/rfs/hhg036](https://doi.org/10.1093/rfs/hhg036), Section 1 (equations (1)–(3), the investment technology and the manager's utility), Section 1.3 (equation (11)) and Section 2 (equations (13)–(16)); read from the published typeset article in the EPFL repository.
