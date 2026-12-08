# Extensive margin in one-sided Ss models

Fix a band width $w = S - s > 0$. In the Caplin–Spulber model as presented in the source, a firm's state is its price gap $x \in (-w, 0]$, its price minus its target $m_t + S$; when the gap reaches $-w$ the firm raises its price by $w$ and sets its gap to $0$. Money $m_t$ has continuous increasing sample paths.

1. *Neutrality under a uniform cross-section* (equation (2)). If the cross-section of gaps is uniform on $(-w, 0]$, a monetary expansion of size $\Delta m$ triggers the adjustment of a fraction $\Delta m/w$ of firms, each raising its price by $w$, so the price level rises by $\Delta m$ and output does not change; the uniform cross-section is invariant.
2. *Strategic complementarities* (equations (7)–(9)). If the target price is $(1-a)m_t + ap_t$ with $a \in [0, 1/2)$, $w = 2$, money grows at the constant rate $\mu$ and the initial cross-section is uniform on $[-3/2, -1/2]$, then over a short period $\Delta t$ the price level changes by $0$ when no firm is adjusting and by $(2 - 2a)\mu\Delta t/(1 - 2a)$ when some firms are adjusting.
3. *Calvo–Ss hybrid* (equations (10)–(15)). Suppose in addition that each period a firm adjusts with probability $\lambda \in (0, 1)$ regardless of its gap, that money grows by $\mu$ per period with $\mu < w$, and let $\alpha = \lambda/\mu$. The time-average cross-section density on $[-w, 0]$ is

    $$f_A(x) = \frac{\alpha e^{\alpha(x + w)}}{e^{\alpha w} - 1},$$

    and, to first order, the adjustment frequency and the flexibility index are

    $$A_\lambda = \lambda\Bigl(1 + \frac{1-\lambda}{e^{\alpha w} - 1}\Bigr),\qquad F_\lambda = \lambda + (1-\lambda)\frac{\alpha w}{e^{\alpha w} - 1},$$

    where the second term of $F_\lambda$ is the contribution of the firms that reach the trigger (the extensive margin). Moreover $\lambda < F_\lambda < 1$ and $F_\lambda > A_\lambda$.

In the source, $x$ is the gap between a firm's price and its target $m_t + S$; firms raise their price by $S - s$ when the gap reaches $s - S$. Section 3 adds Poisson shocks with probability $\lambda$ per period at
which firms adjust regardless of their gap, money grows by $\mu$ per period, and the ODE for $f_A$ is the source's first-order approximation of the ergodic density, taken as given here. Its ergodic
argument that macro and micro flexibility coincide (Property 2), its generalized hazard-function model and intensive–extensive decomposition (Sections 4–5), and its numerical results are not
stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. J. Caballero and E. M. R. A. Engel, "Price stickiness in Ss models: new interpretations of old results", *Journal of Monetary Economics* 54:100–121, 2007, <https://doi.org/10.1016/j.jmoneco.2007.06.020>; read from the article-in-press version, Section 2, equations (1)–(2) and (7)–(9), and Section 3, equations (10)–(15) (pp.103–110).
