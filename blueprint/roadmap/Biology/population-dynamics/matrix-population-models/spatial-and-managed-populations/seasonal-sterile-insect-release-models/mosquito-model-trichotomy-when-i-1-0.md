# Mosquito model: trichotomy when I_1 < 0

This page concerns the seasonal sterile-mosquito suppression model with periodic releases, in the regime where $I_1$, a balance of releases, deaths and births over one period, is negative. It asks which long-term behaviours of the wild population can occur.

**Model.** The wild mosquito density $w(t) \ge 0$ satisfies

$$w' = w\Bigl(\frac{a(t)\, w}{w + g(t)} - \mu(t) - \xi(t)\bigl(w + g(t)\bigr)\Bigr),$$

where $a, \mu, \xi > 0$ are smooth and $T$-periodic (seasonal birth, death and density-dependent mortality), and the sterile population is released periodically: $g(t) = g_0$ on $[iT, iT + \bar T)$ and $g(t) = 0$ on $[iT + \bar T, (i+1)T)$ for every integer $i$, with $g_0 > 0$ and $0 < \bar T < T$. The factor $w/(w+g)$ is the probability that a wild female mates with a wild male. Write $F(t, w)$ for the right-hand side of the equation, $w(t; w_0)$ for the solution with $w(0) = w_0 \ge 0$, and $P(w_0) = w(T; w_0)$ for the Poincaré map. Let

$$I_1 = -\int_0^{\bar T} \xi(t) g_0\, dt - \int_0^T \mu(t)\, dt + \int_{\bar T}^T a(t)\, dt .$$

The origin is asymptotically stable if $P^{n}(w_0) \to 0$ as $n \to \infty$ for every $w_0$ in some neighborhood of $0$ in $[0, \infty)$. A periodic solution here is a $T$-periodic solution, one with $p(t + T) = p(t)$ for all $t$, and it is nontrivial if it is not $w \equiv 0$. A periodic solution is identified with its value at $t = 0$, so $w^*$, $w_1^*$ and $w_2^*$ denote nontrivial periodic solutions and also their initial values, and $(0, w_1^*)$ and $(w_1^*, \infty)$ are intervals of initial values $w(0)$. A solution starts below (above) $w^*$ if $w(0) < w^*(0)$ (resp. $w(0) > w^*(0)$), and it converges to $w^*$ if $w(t) - w^*(t) \to 0$ as $t \to \infty$. The basin of a periodic solution $p$ is the set of initial values whose solutions satisfy $w(t) - p(t) \to 0$ as $t \to \infty$, and the basin of $0$ is the set of initial values whose solutions tend to $0$.

**Theorem.** If $I_1 < 0$, the origin is asymptotically stable and exactly one of the following holds: (i) no nontrivial periodic solution exists and all solutions tend to $0$ (successful suppression); (ii) a unique nontrivial periodic solution $w^*$ exists, solutions starting below it go to $0$ and those above converge to it; (iii) exactly two nontrivial periodic solutions $w_1^* < w_2^*$ exist, with $(0, w_1^*)$ in the basin of $0$ and $(w_1^*, \infty)$ in the basin of $w_2^*$ (bistability).

## Expansion

The Poincaré map satisfies $P'(0) = \exp\bigl(\int_0^T \partial_w F(t, 0)\, dt\bigr) = e^{I_1}$, which gives the stability of the origin. Combined with the bound of at most three periodic orbits and with $P(w) < w$ for large $w$, the ordering of fixed points yields the trichotomy.

## Sources

- R. Fernández-Martínez, A. Ruiz-Herrera, "Mosquito population suppression models with seasonality and d-concave equations", *Journal of Dynamics and Differential Equations* (2026), Theorem 3.2 and Proposition 3.1 ii), <https://doi.org/10.1007/s10884-025-10481-z> (preprint arXiv:2509.05807).
