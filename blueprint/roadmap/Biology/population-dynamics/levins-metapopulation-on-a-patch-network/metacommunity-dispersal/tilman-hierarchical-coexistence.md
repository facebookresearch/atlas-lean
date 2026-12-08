# Hierarchical coexistence and the two-species competition–colonization threshold

In the Hastings–Tilman competition–colonization metacommunity, equilibrium patch occupancies decouple recursively from strongest to weakest competitor, and a fugitive species coexists with a superior competitor iff $c_2 > c_1(c_1 + m_2 - m_1) / m_1$.

**Setting.** Consider the $n$-species Hastings–Tilman metacommunity with colonization rates $c_i > 0$ and extinction rates $m_i > 0$.

**Theorem (Recursive coexistence and the two-species threshold).**

1. **Recursive positive equilibrium:** Because species $i$'s dynamics depend only on $p_1, \dots, p_i$, the unique candidate interior equilibrium $(p_1^*, \dots, p_n^*)$ is given recursively by

$$p_1^* = 1 - \frac{m_1}{c_1}, \qquad p_k^* = 1 - \frac{m_k}{c_k} - \sum_{j=1}^{k-1} p_j^* \left(1 + \frac{c_j}{c_k}\right) \qquad (k = 2, \dots, n),$$

and satisfies $p_k^* > 0$ for all $k$ if and only if $c_1 > m_1$ and each subsequent species satisfies the invasion inequality

$$c_k \left(1 - \sum_{j=1}^{k-1} p_j^*\right) > m_k + \sum_{j=1}^{k-1} c_j\, p_j^*.$$

2. **Two-species trade-off threshold ($n = 2$):** When $c_1 > m_1$, species $2$ invades and coexists at a unique positive equilibrium $(p_1^*, p_2^*)$ if and only if

$$c_2 > \frac{c_1(c_1 + m_2 - m_1)}{m_1},$$

which for equal mortality $m_1 = m_2 = m$ simplifies to $c_2 > c_1^2 / m$, with $p_2^* = m / c_1 - c_1 / c_2 > 0$.

## Depends on

- [Hastings–Tilman competition–colonization metacommunity model](tilman-competition-colonization-metacommunity-model.md)

## Proof depends on

- [Hastings–Tilman competition–colonization metacommunity model](tilman-competition-colonization-metacommunity-model.md)

## Sources

- D. Tilman, "Competition and Biodiversity in Spatially Structured Habitats", *Ecology* 75(1) (1994), 2–16, Eqs. (4.2)–(4.3) and (7). <https://doi.org/10.2307/1939377>
