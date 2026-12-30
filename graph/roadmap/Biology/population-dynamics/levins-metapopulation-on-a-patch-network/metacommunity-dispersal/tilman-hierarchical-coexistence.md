# Hierarchical coexistence and the two-species competition–colonization threshold

In the Hastings–Tilman competition–colonization metacommunity, equilibrium patch occupancies decouple recursively from strongest to weakest competitor, and when $c_1 > m_1$ a fugitive species coexists with a superior competitor iff $c_2 > c_1(c_1 + m_2 - m_1) / m_1$.

**Setting.** Consider the $n$-species [Hastings–Tilman metacommunity](tilman-competition-colonization-metacommunity-model.md), $n \ge 1$, with colonization rates $c_i > 0$ and extinction rates $m_i > 0$. An *equilibrium* is a point $p$ of the simplex $\Delta = \{p \in [0, 1]^n : \sum_{i=1}^n p_i \le 1\}$ at which the vector field of the model vanishes, and it is *positive* if $p_k > 0$ for every $k$.

**Theorem (Recursive coexistence and the two-species threshold).**

1. **Recursive positive equilibrium:** Species $i$'s dynamics depend only on $p_1, \dots, p_i$. The recursion

$$p_1^* = 1 - \frac{m_1}{c_1}, \qquad p_k^* = 1 - \frac{m_k}{c_k} - \sum_{j=1}^{k-1} p_j^* \left(1 + \frac{c_j}{c_k}\right) \qquad (k = 2, \dots, n)$$

has exactly one solution $p^* = (p_1^*, \dots, p_n^*) \in \mathbb R^n$, and it is the unique candidate for a positive equilibrium: a point $p \in \Delta$ with $p_k > 0$ for all $k$ is an equilibrium if and only if $p = p^*$. It satisfies $p_k^* > 0$ for all $k$ if and only if $c_1 > m_1$ and each subsequent species satisfies the invasion inequality

$$c_k \left(1 - \sum_{j=1}^{k-1} p_j^*\right) > m_k + \sum_{j=1}^{k-1} c_j\, p_j^* \qquad (k = 2, \dots, n).$$

In that case $\sum_{k=1}^n p_k^* < 1$, so $p^*$ is an interior point of $\Delta$.

2. **Two-species trade-off threshold ($n = 2$):** When $c_1 > m_1$, the invasion inequality of species $2$ holds if and only if

$$c_2 > \frac{c_1(c_1 + m_2 - m_1)}{m_1},$$

and there is a unique positive equilibrium if and only if the same inequality holds. Every positive equilibrium is $(p_1^*, p_2^*)$. For equal mortality $m_1 = m_2 = m$ the threshold simplifies to $c_2 > c_1^2 / m$, and $p_2^* = m / c_1 - c_1 / c_2$, which is positive when the threshold holds.

## Sources

- D. Tilman, "Competition and Biodiversity in Spatially Structured Habitats", *Ecology* 75(1) (1994), 2–16, Eqs. (4.2)–(4.3) and (7). <https://doi.org/10.2307/1939377>
