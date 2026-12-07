# Mosquito model: dynamics when I_1 = 0

This page concerns the seasonal sterile-mosquito suppression model with periodic releases at the threshold $I_1 = 0$, where $I_1$ is a balance of releases, deaths and births over one period. It asks which long-term behaviour occurs, depending on the second derivative of the Poincaré map at $0$.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. Write $w(t; w_0)$ for the solution with $w(0) = w_0 \ge 0$, and $P(w_0) = w(T; w_0)$ for the Poincaré map, which is smooth on $[0, \infty)$. $P''(0)$ is the second derivative of $P$ at $0$. Let

$$I_1 = -\int_0^{\bar T} \xi(t) g_0\, dt - \int_0^T \mu(t)\, dt + \int_{\bar T}^T a(t)\, dt .$$

A periodic solution here is a $T$-periodic solution $p$, one with $p(t + T) = p(t)$ for all $t$, and it is nontrivial if it is not $w \equiv 0$. It is attracting if $w(t; w_0) - p(t) \to 0$ as $t \to \infty$ for every $w_0 > 0$. A solution goes extinct if $w(t) \to 0$ as $t \to \infty$.

**Proposition.** If $I_1 = 0$, a nontrivial attracting periodic solution exists when $P''(0) > 0$, and all solutions go extinct when $P''(0) \le 0$.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Proposition 3.2, <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
