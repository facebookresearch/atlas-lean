# A three-round delay pattern on the triangle

Take the triangle with distinct vertices $S,A,B$, all three pairs adjacent, and source $S$. For round-delayed amnesiac flooding define $d_0(j,v,e)$ for round $j\in\mathbb N$, vertex $v$ and edge $e$ to be zero on the following edge and one on the other two, independently of $v$:

- $\{S,B\}$ if $j\equiv 0\pmod 3$;
- $\{S,A\}$ if $j\equiv 1\pmod 3$;
- $\{A,B\}$ if $j\equiv 2\pmod 3$.

## Depends on

- [Round-delayed amnesiac flooding](round-delayed-amnesiac-flooding.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, §6, definition of the basic delay function before Lemma 6, p. 13 (authors’ copy).
