# Mosquito model: bistability iff P(K) > K

This page concerns the seasonal sterile-mosquito suppression model with periodic releases, in the regime where $I_1$, a balance of releases, deaths and births over one period, is negative. It asks how to test with the Poincaré map whether the model has two nontrivial periodic solutions.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. Write $w(t; w_0)$ for the solution with $w(0) = w_0 \ge 0$, and $P(w_0) = w(T; w_0)$ for the Poincaré map. Let

$$I_1 = -\int_0^{\bar T} \xi(t) g_0\, dt - \int_0^T \mu(t)\, dt + \int_{\bar T}^T a(t)\, dt .$$

A $T$-periodic solution is a solution with $w(t + T) = w(t)$ for all $t$, and it is nontrivial if it is not $w \equiv 0$. Case (iii) is the case in which the equation has exactly two nontrivial $T$-periodic solutions (bistability).

**Proposition.** Assume $I_1 < 0$. Case (iii) holds iff the Poincaré map $P$ satisfies $P(K) > K$ for some $K > 0$.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Corollary 3.1, <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
