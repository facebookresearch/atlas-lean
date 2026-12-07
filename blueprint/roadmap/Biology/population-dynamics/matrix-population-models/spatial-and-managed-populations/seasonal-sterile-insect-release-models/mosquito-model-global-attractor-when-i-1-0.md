# Mosquito model: global attractor when I_1 > 0

This page concerns the seasonal sterile-mosquito suppression model with periodic releases, in the regime where $I_1$, a balance of releases, deaths and births over one period, is positive. It asks how the origin and the positive solutions behave in the long run.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. Write $F(t, w)$ for the right-hand side of the equation, $w(t; w_0)$ for the solution with $w(0) = w_0 \ge 0$, and $P(w_0) = w(T; w_0)$ for the Poincaré map. Let

$$I_1 = -\int_0^{\bar T} \xi(t) g_0\, dt - \int_0^T \mu(t)\, dt + \int_{\bar T}^T a(t)\, dt .$$

The origin is unstable if $P^{-n}(w_0) \to 0$ as $n \to \infty$ for every $w_0$ in some neighborhood of $0$ in $[0, \infty)$. A $T$-periodic solution $p$ (one with $p(t + T) = p(t)$ for all $t$) is nontrivial if it is not $w \equiv 0$, and it attracts every positive solution if $w(t; w_0) - p(t) \to 0$ as $t \to \infty$ for every $w_0 > 0$.

**Theorem.** If $I_1 > 0$, the origin is unstable and a nontrivial $T$-periodic solution attracts every positive solution.

## Expansion

The Poincaré map satisfies $P'(0) = \exp\bigl(\int_0^T \partial_w F(t, 0)\, dt\bigr) = e^{I_1}$, which gives the stability of the origin.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Theorem 3.1 and Proposition 3.1 i), <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
