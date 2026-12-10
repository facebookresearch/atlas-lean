# Mosquito model: at most three periodic solutions

This page concerns the seasonal sterile-mosquito suppression model with periodic releases. It asks how many $T$-periodic solutions the model can have.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. A $T$-periodic solution is a solution with $w(t + T) = w(t)$ for all $t$. Write $F(t, w)$ for the right-hand side of the equation, $w(t; w_0)$ for the solution with $w(0) = w_0 \ge 0$, and $P(w_0) = w(T; w_0)$ for the Poincaré map.

**Theorem.** The equation has at most three $T$-periodic solutions (including $w \equiv 0$).

## Expansion

The bound on the number of periodic orbits comes from d-concavity of the nonlinearity in $w$ (for these population models tied to a positive third derivative on each phase where the right-hand side is smooth), which via the formulas for $P'$ and $P''$ in terms of $\partial_w F$ along solutions prevents $P(w) - w$ from having more than three zeros.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Theorem 2.1, <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
