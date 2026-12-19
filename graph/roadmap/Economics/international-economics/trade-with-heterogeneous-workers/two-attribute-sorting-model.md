# Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers

Workers bundle two positive attributes $(H, L)$ and sort across a continuum of industries $i \in [0, 1]$; the model sends the technology, worker endowments and demands of $n + 1$ countries to the set of their competitive equilibria with common prices.

**Definition.** Fix a natural number $n$; the countries are $c = 0, 1, \dots, n$, and the industries are the points $i$ of $[0, 1]$. *Model data* consist of a task function $T : \mathbb{R}^3 \to \mathbb{R}$, for each country $c$ a function $f_c : \mathbb{R}^2 \to \mathbb{R}$ (the density of worker types $(s, l)$) and a demand function $d_c$ that assigns to each price function $P$ a function $i \mapsto d_c(P, i)$ on $\mathbb{R}$, and optionally, for each country $c$, normal parameters $(\mu_c, \sigma_{s,c}, \sigma_{l,c}, \rho_c) \in \mathbb{R}^4$. A *state* consists of a price function $P : \mathbb{R} \to \mathbb{R}$ and an assignment $i : \mathbb{R} \to \mathbb{R}$, $s \mapsto i(s)$. The *Ohnsorge–Trefler model* sends the data to the set of states that satisfy the following conditions, so that a state lies in this set if and only if the data satisfy the technology and endowment conditions and the state satisfies the equilibrium conditions. Neither existence nor uniqueness of an equilibrium is asserted.

*Notation.* Earnings are $W(H, L, i) = P(i)\,T(H/L, 1, i)\,L$. With $s = \ln(H/L)$ and $l = \ln L$, write $p(i) = \ln P(i)$, $t(s, i) = \ln T(e^{s}, 1, i)$ and $w(s, l, i) = p(i) + t(s, i) + l$. Country $c$'s *worker law* is the measure on $\mathbb{R}^2$ with density $\max(f_c, 0)$ with respect to Lebesgue measure, and $F_c(s, l)$ is its mass of $(-\infty, s] \times (-\infty, l]$. The *intensity* of industry $i$ at a bundle $(H, L)$ is $(\partial T/\partial H)/(\partial T/\partial L)$ at $(H, L, i)$, the partial derivatives taken with the other two arguments fixed.

*Technology.* On $D = (0, \infty)^2 \times [0, 1]$:

- $T(H, L, i) > 0$;
- $(H, L, i) \mapsto T(H, L, i)$ is differentiable on $D$, with derivatives taken within $D$ (one-sided in $i$ at $i = 0$ and $i = 1$), and this derivative is again differentiable on $D$;
- $\partial T/\partial H > 0$ and $\partial T/\partial L > 0$;
- constant returns: $T(kH, kL, i) = k\,T(H, L, i)$ for every $k > 0$;
- no factor intensity reversals: for every $H, L > 0$ the intensity is strictly increasing in $i$ on $[0, 1]$.

*Endowments.* For every country $c$, $f_c \ge 0$ is measurable and integrable with $\int f_c = 1$. If normal parameters are given, then for every $c$: $\sigma_{s,c} > 0$, $\sigma_{l,c} > 0$ and $|\rho_c| < 1$; country $c$'s worker law is Gaussian; its mean of $s$ is $\mu_c$ and of $l$ is $0$; and $\mathbb{E}[(s - \mu_c)^2] = \sigma_{s,c}^2$, $\mathbb{E}[l^2] = \sigma_{l,c}^2$ and $\mathbb{E}[(s - \mu_c)\,l] = \rho_c\,\sigma_{s,c}\,\sigma_{l,c}$. Otherwise no distribution is imposed.

*Equilibrium.* Write $Y_c(s) = \int_{-\infty}^{\infty} e^{t(s, i(s)) + l} f_c(s, l)\,dl$, country $c$'s output per unit of $s$ of the industry $i(s)$.

- Prices: $P(i) > 0$ for $i \in [0, 1]$, and $P$ is measurable.
- Sorting: $i$ is measurable, $i(s) \in [0, 1]$ for every $s$, and $i(s)$ maximizes $p(j) + t(s, j)$ over $j \in [0, 1]$.
- Output: for every $c$ and $s$, $l \mapsto e^{t(s, i(s)) + l} f_c(s, l)$ is integrable, and $Y_c$ is measurable and integrable.
- Demand: for every $c$, $d_c(P, \cdot)$ is nonnegative on $[0, 1]$, measurable, and integrable on $[0, 1]$.
- Values: $s \mapsto P(i(s))\,Y_c(s)$ is integrable, and $i \mapsto P(i)\,d_c(P, i)$ is integrable on $[0, 1]$.
- International market clearing: $\sum_c \nu_c = \sum_c \delta_c$ as measures on $\mathbb{R}$, where country $c$'s supply $\nu_c$ is the image under $s \mapsto i(s)$ of the measure with density $\max(Y_c, 0)$ with respect to Lebesgue measure, and its demand $\delta_c$ is the measure on $[0, 1]$ with density $\max(d_c(P, \cdot), 0)$.
- Balanced trade: for every $c$, $\int_{-\infty}^{\infty} P(i(s))\,Y_c(s)\,ds = \int_0^1 P(i)\,d_c(P, i)\,di$.

All countries face the same producer prices $P$, and a worker's choice of industry depends only on $s$.

## Remarks

The source's claims beyond the statement above.

- On the task function: "We assume that $T$ is twice differentiable in its arguments and increasing in $H$ and $L$. This implies that $t$ is twice differentiable in $(s, i)$ with $t_s > 0$ ($t_s$ is the derivative of $t$ with respect to $s$)." (footnote 3).
- On sorting: "A type $(s, l)$ worker chooses the industry that maximizes $w(s, l, i)$. Note that the optimal choice of industry, $i(s)$, depends on comparative advantage $s$, not on absolute advantage $l$." (Section II).
- On endowments: "For many of the results of this paper we follow the time-honored tradition in the Roy literature of assuming that $s$ and $l$ are bivariate normal" (Section III).

## Sources

- F. Ohnsorge and D. Trefler, "Sorting it out: international trade with heterogeneous workers", *Journal of Political Economy* 115(5):868–892, 2007, <https://doi.org/10.1086/523657>: Section II (the task function, earnings, log-linearization (1)–(2), industry ordering, footnote 3), Section III (endowments and normality (3)) and Section V (industry output (6) and the definition of equilibrium). (Read in the published version.)
