# Halting and termination of flooding on a triangle

Let $M$ be a Turing machine and $x$ an input to it. Halting within $j$ steps means reaching a halting configuration in at most $j$ transitions from the initial configuration on $x$. On the triangle with source $S$, modify the three-round delay pattern $d_0$ as follows. For each round $j\in\mathbb N$, vertex $v$ and edge $e$, set

$$
d(j,v,e)=
\begin{cases}
0 & \text{if } M \text{ halts on } x \text{ within } j \text{ steps},\\
d_0(j,v,e) & \text{otherwise}.
\end{cases}
$$

This computable delay function satisfies the finite delay property. Round-delayed amnesiac flooding from $S$ under $d$ terminates if and only if $M$ halts on $x$.

## Depends on

- [Round-delayed amnesiac flooding](round-delayed-amnesiac-flooding.md)
- [A three-round delay pattern on the triangle](triangle-delay.md)
- [Halting of a single-tape machine](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md), for the single-tape case used in the undecidability result.

## Proof depends on

- [The three-round delay pattern gives a periodic infinite schedule](periodic-flooding-on-a-triangle.md)
- [Periodic infinite schedules preclude termination](periodic-schedules-do-not-terminate.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, §6, proof of Theorem 5, p. 14 (authors’ copy).
