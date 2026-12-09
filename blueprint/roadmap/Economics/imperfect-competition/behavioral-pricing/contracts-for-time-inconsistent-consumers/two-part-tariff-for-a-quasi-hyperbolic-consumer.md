# Two-part tariff for a quasi-hyperbolic consumer

A monopolist offers a consumer a two-part tariff $(L, p)$ at $t = 0$: a lump-sum fee $L$ and a per-use price $p$, both
paid at $t = 1$. If the consumer rejects, she gets her reservation utility $\bar u$ and the firm earns nothing. If she
accepts, she learns at $t = 1$ a cost $c$ drawn from a distribution $F$ on $\mathbb{R}$ with a strictly positive density
$f$, and chooses to consume or not; consuming costs her $c$ and $p$ at $t = 1$ and gives her the benefit $b > 0$ at
$t = 2$. The firm incurs a setup cost $K \ge 0$ at $t = 1$ when the contract is signed and a per-use cost $a \ge 0$ when
she consumes, and discounts by $\delta$.

The consumer has quasi-hyperbolic discounting with parameters $0 < \beta \le 1$ and $0 < \delta$: utilities $u_s$ at
dates $s \ge t$ are worth $u_t + \beta \sum_{s > t} \delta^{s - t} u_s$ at date $t$. She believes that her future
short-run discount factor is $\hat\beta$, with $\beta \le \hat\beta \le 1$. At $t = 1$, consuming is worth
$-c - p + \beta\delta b$ to her and not consuming $0$, so she consumes when $c \le \beta\delta b - p$, using it when
indifferent; at $t = 0$ she evaluates her future choice with $\hat\beta$ in place of $\beta$ and so expects to consume when
$c \le \hat\beta\delta b - p$. The firm's problem
is

$$\max_{L, p}\ \delta\bigl\{L - K + F(\beta\delta b - p)\,(p - a)\bigr\}
\quad\text{subject to}\quad
\beta\delta\Bigl[-L + \int_{-\infty}^{\hat\beta\delta b - p} (\delta b - p - c)\,dF(c)\Bigr] = \beta\delta\bar u .$$

The density $f$ has *asymptotically bounded peaks* if there are $M$ and $z$ with $f(y'') \le M f(y')$ whenever
$z < |y'| < |y''|$ and $y' y'' > 0$.

## Depends on

None.

## Proof depends on

None: the consumption rules above follow from the stated preferences by comparing two numbers.

## Sources

- S. DellaVigna and U. Malmendier, "Contract design and self-control: theory and evidence", *Quarterly Journal of Economics* 119(2):353–402, 2004, <https://doi.org/10.1162/0033553041382111>, Section II.A–II.C: the setting, the quasi-hyperbolic preferences (1) with naiveté $\hat\beta$, the
  consumer's choices, the firm's problem (2)–(3), and Assumption ABP, pp. 358–362.
