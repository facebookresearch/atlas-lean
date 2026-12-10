# Is Local CRPCoupling

A local common-reaction-path coupling at the times $s_0, s_1, \dots$ of two reaction
networks with reaction vectors $\zeta_k$ and intensities $\lambda_k$ and $\lambda'_k$: the
processes $X$ and $Z$ start at a common random initial state $x_0$ in $\mathbb Z^d$, independent
of a family $Y_{km}$ of independent unit-rate Poisson processes with càdlàg paths, one for each
reaction $k$ and interval $m$, and almost surely $X(0) = Z(0) = x_0$ and, for every $m$ and every
$t \in [s_m, s_{m+1}]$,

$$
X(t) = X(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda_k(X(v))\,dv\Big) \zeta_k,
$$

$$
Z(t) = Z(s_m) + \sum_k Y_{km}\Big(\int_{s_m}^t \lambda'_k(Z(v))\,dv\Big) \zeta_k.
$$

So each interval uses a fresh driver for each reaction, shared by $X$ and $Z$, with both internal
clocks restarted at its left endpoint; the equations include the right endpoint to identify the
next initial state. The integrated intensities of $X$ and $Z$ are almost surely finite on every
bounded interval, and $x_0$, $X$ and $Z$ are measurable.
