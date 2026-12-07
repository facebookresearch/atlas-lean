# Mosquito model: global existence and bound

This page concerns the seasonal sterile-mosquito suppression model with periodic releases. It asks whether every solution exists for all future time, and how large the wild mosquito density can eventually be.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. Here $\limsup_t$ is taken as $t \to \infty$, and $\max_t$ is taken over $t \in [0, T]$.

**Proposition.** Solutions exist globally, and $\limsup_t w(t) \le \max_t a(t)/\xi(t)$.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Proposition 2.1, <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
