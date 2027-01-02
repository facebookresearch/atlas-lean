# Hall martingale theorem for consumption

Under the permanent-income hypothesis with a constant interest rate equal to the rate of time preference, marginal utility follows a martingale; with quadratic utility consumption itself is a martingale, so no other current information predicts its change.

**Setting.** A consumer maximizes $\mathbb{E}_0\sum_{t\ge0}\beta^tu(c_t)$ with $\beta\in(0,1)$, holding a single risk-free asset with constant gross return $R>0$: $a_{t+1}=R(a_t+y_t-c_t)$, with stochastic income $y_t$ and a no-Ponzi condition. Assume the optimum is interior at every date, so no borrowing limit binds and small transfers of consumption between $t$ and $t+1$ are feasible in both directions. Assume also that $\mathbb{E}|u'(c_t)|<\infty$ for every $t$ and that expected utility can be differentiated with respect to such a transfer under the conditional expectation; for concave $u$ this holds if small transfers leave expected utility finite.

**Theorem (Hall 1978).**

1. The optimal plan satisfies $u'(c_t)=\beta R\,\mathbb{E}_t[u'(c_{t+1})]$; in particular, if $\beta R=1$, then $u'(c_t)$ is a martingale.
2. If $u(c)=-\tfrac12(\bar c-c)^2$ with $c_t<\bar c$ at all dates and $\beta R=1$, then $\mathbb{E}_t[c_{t+1}]=c_t$, so $c_{t+1}=c_t+\varepsilon_{t+1}$ with $\mathbb{E}_t[\varepsilon_{t+1}]=0$, and $\mathbb{E}[Z_t\varepsilon_{t+1}]=0$ for every bounded date-$t$ measurable $Z_t$ (more generally, whenever the product is integrable).

**Proof.** At an interior optimum, shifting a small amount of consumption between $t$ and $t+1$, in either direction, is feasible at rate $R$ and has no first-order effect on expected utility, giving the Euler equation. With quadratic utility $u'(c)=\bar c-c$ is affine, so the martingale property transfers to $c_t$, and orthogonality follows from the law of iterated expectations.

## Depends on

None.

## Proof depends on

- [Euler equation and transversality](../../recursive-dynamic-programming/euler-equation-and-transversality.md)

## Sources

- [Hall (1978), Stochastic Implications of the Life Cycle-Permanent Income Hypothesis: Theory and Evidence, Journal of Political Economy 86(6), 971-987](https://doi.org/10.1086/260724)
