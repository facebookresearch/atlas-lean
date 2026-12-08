# Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems

Every deterministic single-tape Turing machine running in time $t(n)$ can be simulated by a $2$-tag system in polynomial time $O(t(n)^4 (\log t(n))^2)$, eliminating the exponential slowdown of Cocke and Minsky's unary encoding.

In Cocke and Minsky's $1964$ construction, encoding a Turing machine tape of length $s$ as unary blocks of length $2^s$ incurs an exponential time blow-up $2^{O(t)}$ when simulating a Turing machine running for $t$ steps.

**Theorem (Woods–Neary).** For every deterministic single-tape Turing machine $M$ running in time $t \ge 2$ on an input of length $n$, there exists a $2$-tag system $T_M$ (and polynomial-time input/output encodings) that simulates $M$ in time

$$
O\bigl(t^4 (\log t)^2\bigr)
$$

steps (with dataword length bounded polynomially in $t$). Consequently, every universal computing model that simulates $2$-tag systems with polynomial overhead, including cyclic tag systems, Rule 110, and Rogozhin's small universal Turing machines, is polynomially time-universal rather than merely Turing-universal.

**Proof sketch.** Woods and Neary avoid unary tape encoding by simulating a single-tape Turing machine in two stages: first converting $M$ to an equivalent *clockwise Turing machine* (moving in one direction around a circular tape in time $O(t^2)$), and then encoding the circular tape directly as a linear-length string of symbols in a $2$-tag system where each symbol carries fixed-width state/tape information and each complete sweep around the tag queue simulates one step of the clockwise machine in polynomial time, yielding total simulation time $O(t^4 (\log t)^2)$.

## Depends on

- [Tag systems and cyclic tag systems](../../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Cocke–Minsky 2-tag universality and deletion-number optimality](cocke-minsky-two-tag-simulation.md)

## Proof depends on

- [Cocke–Minsky 2-tag universality and deletion-number optimality](cocke-minsky-two-tag-simulation.md)
- [Cyclic tag systems emulate tag systems](../../../equivalence-of-models/tag-systems/cyclic-tag-systems-emulate-tag-systems.md)

## Sources

- D. Woods and T. Neary, "On the time complexity of 2-tag systems and small universal Turing machines", in *FOCS 2006*, IEEE, 2006, pp. 439–448, [doi:10.1109/FOCS.2006.55](https://doi.org/10.1109/FOCS.2006.55) (Theorem 1: $O(t^4 (\log t)^2)$ simulation of Turing machines by $2$-tag systems).
- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Section 2: polynomial-time simulation via $2$-tag systems).
