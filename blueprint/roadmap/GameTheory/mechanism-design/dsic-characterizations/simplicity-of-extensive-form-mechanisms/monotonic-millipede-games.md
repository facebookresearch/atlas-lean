# Monotonic millipede games

A [millipede game](millipede-games.md) is *monotonic* if for every agent $i$ and histories $h, h'$ such that $(h, a^*) \subseteq h'$ for a passing action $a^*$ at $h$, $i$ moves at $h$, either $i$ moves at $h'$ or $h'$ is terminal, and $i$ does not move strictly between $h$ and $h'$, either $C_i(h) \subseteq C_i(h')$ or $P_i(h) \setminus C_i(h) \subseteq C_i(h')$.

## Depends on

- [Millipede games](millipede-games.md)

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Section 4.2 (p. 1513).
