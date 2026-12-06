# Hierarchical coexistence and two-species habitat-destruction threshold

In the Hastings–Tilman competition–colonization metacommunity, equilibrium patch occupancies decouple recursively from strongest to weakest competitor, a fugitive species coexists with a superior competitor iff $c_2 > c_1(m_2 + c_1 H - m_1) / m_1$, and in a two-species hierarchy habitat destruction eliminates the dominant competitor first.

**Setting.** Consider the $n$-species Hastings–Tilman metacommunity with habitable fraction $H = 1 - D \in (0, 1]$, colonization rates $c_i > 0$, and extinction rates $m_i > 0$.

**Theorem (Recursive coexistence and two-species habitat-destruction extinction).**

1. **Recursive positive equilibrium:** Because species $i$'s dynamics depend only on $p_1, \dots, p_i$, the unique candidate interior equilibrium $(p_1^*, \dots, p_n^*)$ is given recursively by

$$p_1^* = H - \frac{m_1}{c_1}, \qquad p_k^* = H - \sum_{j=1}^{k-1} p_j^* - \frac{m_k + \sum_{j=1}^{k-1} c_j\, p_j^*}{c_k} \qquad (k = 2, \dots, n),$$

and satisfies $p_k^* > 0$ for all $k$ if and only if $c_1 H > m_1$ and each subsequent species satisfies the invasion inequality

$$c_k \left(H - \sum_{j=1}^{k-1} p_j^*\right) > m_k + \sum_{j=1}^{k-1} c_j\, p_j^*.$$

2. **Two-species trade-off threshold ($n = 2$):** When $c_1 H > m_1$, species $2$ invades and coexists at a unique positive equilibrium $(p_1^*, p_2^*)$ if and only if

$$c_2 > \frac{c_1(m_2 + c_1 H - m_1)}{m_1},$$

which for $H = 1$ and equal mortality $m_1 = m_2 = m$ simplifies to $c_2 > c_1^2 / m$, with $p_2^* = m / c_1 - c_1 / c_2 > 0$.

3. **Two-species habitat-destruction extinction order ($n = 2$):** Suppose two species coexist at $D = 0$ ($H = 1$) with $m_1 / c_1 > m_2 / c_2$. As habitat destruction $D = 1 - H$ increases across $[0, 1 - m_1 / c_1)$, species $1$'s equilibrium $p_1^*(D) = 1 - D - m_1/c_1$ decreases linearly to $0$ at $D_1 = 1 - m_1 / c_1$, while species $2$'s equilibrium $p_2^*(D) = m_1/c_1 - (m_2 - m_1 + c_1(1 - D))/c_2$ strictly increases in $D$ (since $dp_2^*/dD = c_1/c_2 > 0$) and remains positive up to $D_2 = 1 - m_2 / c_2 > D_1$. Thus habitat destruction drives the dominant competitor extinct first in the two-species hierarchy. (For $n \ge 3$, an inferior species with a narrow invasion margin can be lost before $D_1$.)

## Depends on

- [Hastings–Tilman competition–colonization metacommunity model](tilman-competition-colonization-metacommunity-model.md)

## Proof depends on

- [Hastings–Tilman competition–colonization metacommunity model](tilman-competition-colonization-metacommunity-model.md)

## Sources

- D. Tilman, "Competition and Biodiversity in Spatially Structured Habitats", *Ecology* 75(1) (1994), 2–16, Eqs. (3)–(9). <https://doi.org/10.2307/1939377>
- D. Tilman, R. M. May, C. L. Lehman, and M. A. Nowak, "Habitat destruction and the extinction debt", *Nature* 371 (1994), 65–66. <https://doi.org/10.1038/371065a0>
