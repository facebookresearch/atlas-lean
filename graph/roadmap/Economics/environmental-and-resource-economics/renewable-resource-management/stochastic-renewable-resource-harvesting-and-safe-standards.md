# Stochastic renewable resource harvesting and safe standards of conservation

In the model of Mitra and Roy, time is discrete. At each date the planner observes the stock $y_t \ge 0$ and splits it into harvest $c_t \ge 0$ and escapement $x_t = y_t - c_t \ge 0$; next period's stock is $y_{t+1} = f(x_t, r_{t+1})$, where the shocks $r_t$ are i.i.d. with distribution $\mu$ supported on $[a, b]$, $0 < a < b < \infty$. The growth function $f : \mathbb{R}_+ \times [a, b] \to \mathbb{R}_+$ satisfies:

1. $f(x, r)$ is strictly increasing in $x$, non-decreasing in $r$, and $f(0, r) = 0$;
2. $f$ is continuous, differentiable in $x > 0$, with $f'(x, r)$ continuous on $(0,\infty) \times [a,b]$;
3. there is $\bar x > 0$ with $f(x, b) < x$ for all $x \ge \bar x$, and $y_0 \in (0, \bar x]$;
4. $\nu = \inf_r \liminf_{x \downarrow 0} f'(x, r) > 0$;
5. with $\hat x(r)$ the supremum of the maximizers of the average product $f(x, r)/x$ when $\liminf_{x \downarrow 0} f(x, r)/x < \infty$, and $\hat x(r) = 0$ otherwise, $f(\cdot, r)$ is concave on $[\hat x(r), \infty)$; write $\hat x = \sup_r \hat x(r)$;
6. $\mu\{r : f(x, r) > f(x, a)\} = 1$ for every $x > 0$.

Welfare $u : \mathbb{R}_+ \to \mathbb{R} \cup \{-\infty\}$ is concave with $\lim_{c \downarrow 0} u(c) = u(0)$, continuously differentiable on $(0, \infty)$, and either (i) there is $\xi > 0$ with $u'(c) > 0$ for $c \in (0, \xi)$ and $u'(c) < 0$ for $c > \xi$, or (ii) $u'(c) > 0$ for all $c > 0$ (set $\xi = \infty$ in case (ii)). The planner maximizes $\mathbb{E}\sum_t \delta^t u(c_t)$, $\delta \in (0,1)$, and some policy has value $> -\infty$ from every positive stock. The source considers stationary optimal policies given by measurable selections $H$ of the optimal escapement correspondence; such a policy generates stocks $y_t = f(H(y_{t-1}), r_t)$.

A stock $y^\ast > 0$ is a *safe standard of conservation* if, from every initial stock $y > y^\ast$, optimal stocks satisfy $\liminf_t y_t \ge y^\ast$ almost surely. *Global conservation* holds if there are safe standards in every interval $(0, \epsilon)$; *extinction* from $y$ means $y_t \to 0$ almost surely.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Mitra and S. Roy, "Optimal exploitation of renewable resources under uncertainty and the extinction of species", *Economic Theory* 28(1):1–23, 2006, <https://doi.org/10.1007/s00199-005-0618-5>; published version on a coauthor's website: Section 2 (assumptions (T.1)–(T.7), (U.1)–(U.3)), Section 3.1 (assumption (V.1), equations (3.1)–(3.2)), Section 3.2 (definitions (3.5)–(3.7)).
