# Multiples of c2 are global fixed points for v16

This page concerns the arithmetic fitness model of two periodical species. It asks which pairs of periods are stable when the first species benefits only from emerging together with the second and the second is indifferent, which is the fitness tuple $v_{16}$.

**Model.** Two species $\mathcal{C}_1, \mathcal{C}_2$ emerge synchronously every $c_1$ and $c_2$ years, respectively ($c_1, c_2 \ge 2$ integers). Over the window $[1, T]$, $T = c_1 c_2$, species $\mathcal{C}_1$ emerges $c_2$ times and $\mathcal{C}_2$ emerges $c_1$ times. Local fitness values $f_i \in \{-1, 0, 1\}$ (bad, neutral, good) are assigned only to emergent years, so $f_1(0, \cdot) = f_2(\cdot, 0) = 0$, and are summarized by the **fitness tuple**

$$
v = (\nu_1, \nu_2, \nu_3, \nu_4) = \big(f_1(1,0),\ f_2(0,1),\ f_1(1,1),\ f_2(1,1)\big) \in \{-1, 0, 1\}^4,
$$

where $\nu_1, \nu_2$ are the payoffs of emerging alone and $\nu_3, \nu_4$ the payoffs of co-emerging. The global fitness of each species is its average payoff per emergence,

$$
F_1(c_1, c_2) = \frac{1}{c_2}\sum_{t=1}^{T} f_1(\chi_1(t), \chi_2(t)), \qquad F_2(c_1, c_2) = \frac{1}{c_1}\sum_{t=1}^{T} f_2(\chi_1(t), \chi_2(t)),
$$

with $\chi_i(t) = 1$ in the years $t$ in which $\mathcal{C}_i$ emerges and $\chi_i(t) = 0$ otherwise. Co-emergences in $[1, T]$ occur at the multiples of $\operatorname{lcm}(c_1, c_2)$, so their number is $g = \gcd(c_1, c_2)$, and

$$
F_1 = \frac{\nu_1 (c_2 - g) + \nu_3\, g}{c_2}, \qquad F_2 = \frac{\nu_2 (c_1 - g) + \nu_4\, g}{c_1} .
$$

**Evolutionary dynamics.** Each species in turn proposes a new period $c_i + k$, $k \in \{-p, \dots, p\}$, and accepts it if its own global fitness increases. A pair $(c_1, c_2)$ is a **$p$-fixed point** if no such unilateral change increases either fitness, that is, $F_1(c_1 + k, c_2) \le F_1(c_1, c_2)$ and $F_2(c_1, c_2 + k) \le F_2(c_1, c_2)$ for all $k \in \{-p, \dots, p\}$. It is a **global fixed point** if this holds for every $p$. We write $a \mid b$ when the integer $a$ divides the integer $b$.

**Proposition.** For $v_{16} = (-1, 0, 1, 0)$ (species $\mathcal{C}_1$ benefits only from co-emerging and $\mathcal{C}_2$ is indifferent), every pair with $c_2 \mid c_1$ is a global fixed point.

## Expansion

For $v_{16}$, $F_1 = 2g/c_2 - 1$ is maximal when $g = c_2$, that is, when $c_2$ divides $c_1$, while $F_2 \equiv 0$ imposes nothing.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Proposition 1 (item for $v_{16}$), arXiv:2010.00940, <https://doi.org/10.48550/arXiv.2010.00940>.
