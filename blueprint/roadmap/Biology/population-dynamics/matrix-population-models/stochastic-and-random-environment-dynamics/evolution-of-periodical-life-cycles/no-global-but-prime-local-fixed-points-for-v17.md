# No global but prime local fixed points for v17

This page concerns the arithmetic fitness model of two periodical species in a competition setting, the fitness tuple $v_{17}$. It asks whether some pairs of periods are stable for every mutation size, and which pairs are stable when each species can change its period by at most one year.

**Model.** Two species $\mathcal{C}_1, \mathcal{C}_2$ emerge synchronously every $c_1$ and $c_2$ years, respectively ($c_1, c_2 \ge 2$ integers). Over the window $[1, T]$, $T = c_1 c_2$, species $\mathcal{C}_1$ emerges $c_2$ times and $\mathcal{C}_2$ emerges $c_1$ times. Local fitness values $f_i \in \{-1, 0, 1\}$ (bad, neutral, good) are assigned only to emergent years, so $f_1(0, \cdot) = f_2(\cdot, 0) = 0$, and are summarized by the **fitness tuple**

$$
v = (\nu_1, \nu_2, \nu_3, \nu_4) = \big(f_1(1,0),\ f_2(0,1),\ f_1(1,1),\ f_2(1,1)\big) \in \{-1, 0, 1\}^4,
$$

where $\nu_1, \nu_2$ are the payoffs of emerging alone and $\nu_3, \nu_4$ the payoffs of co-emerging. The tuple studied here is $v_{17} = (1, -1, -1, 0)$. The global fitness of each species is its average payoff per emergence,

$$
F_1(c_1, c_2) = \frac{1}{c_2}\sum_{t=1}^{T} f_1(\chi_1(t), \chi_2(t)), \qquad F_2(c_1, c_2) = \frac{1}{c_1}\sum_{t=1}^{T} f_2(\chi_1(t), \chi_2(t)),
$$

with $\chi_i(t) = 1$ in the years $t$ in which $\mathcal{C}_i$ emerges and $\chi_i(t) = 0$ otherwise. Co-emergences in $[1, T]$ occur at the multiples of $\operatorname{lcm}(c_1, c_2)$, so their number is $g = \gcd(c_1, c_2)$, and

$$
F_1 = \frac{\nu_1 (c_2 - g) + \nu_3\, g}{c_2}, \qquad F_2 = \frac{\nu_2 (c_1 - g) + \nu_4\, g}{c_1} .
$$

**Evolutionary dynamics.** Each species in turn proposes a new period $c_i + k$, $k \in \{-p, \dots, p\}$, and accepts it if its own global fitness increases. A pair $(c_1, c_2)$ is a **$p$-fixed point** if no such unilateral change increases either fitness, that is, $F_1(c_1 + k, c_2) \le F_1(c_1, c_2)$ and $F_2(c_1, c_2 + k) \le F_2(c_1, c_2)$ for all $k \in \{-p, \dots, p\}$. It is a **global fixed point** if this holds for every $p$. A **local fixed point** is a $1$-fixed point.

**Proposition.** Let $v_{17} = (1, -1, -1, 0)$. For $v_{17}$ there is no global fixed point, but every pair with $c_1$ prime and $c_2 < c_1 - 1$ is a local ($p = 1$) fixed point.

## Expansion

Prime periods arise because a prime $c$ shares no factor with any smaller period, so a predator or competitor with a shorter cycle coincides with it only once per window, the minimum possible.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Proposition 1 (item for $v_{17}$), arXiv:2010.00940, <https://doi.org/10.48550/arXiv.2010.00940>.
