# Periodic infinite schedules for round-delayed flooding

For a run of round-delayed amnesiac flooding, let $r(j)$ record the transmissions in round $j$ as pairs of the sending vertex and the edge used. Write $\sigma(j)$ for the configuration consisting of all vertex states in that round together with $r(j)$. The schedule is the sequence of these configurations starting at round zero.

A schedule is *periodic infinite* if there are integers $c\ge 0$ and $\ell\ge 1$ such that $\sigma(j+\ell)=\sigma(j)$ for every $j\ge c$ and $r(j)$ is nonempty for at least one $j$ with $c\le j<c+\ell$.

## Depends on

- [Round-delayed amnesiac flooding](round-delayed-amnesiac-flooding.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, §3.3, pp. 7 to 8, and §5, Definitions 4, 5 and 7, p. 11 (authors’ copy).
