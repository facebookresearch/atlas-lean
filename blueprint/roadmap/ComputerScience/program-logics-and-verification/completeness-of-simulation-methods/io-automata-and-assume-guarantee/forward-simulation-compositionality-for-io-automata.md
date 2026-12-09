# Compositionality of forward simulations for I/O automata

The componentwise product of forward simulations between strongly compatible families of I/O automata with matching external signatures is a forward simulation between their parallel compositions, lifting simulation-based trace refinement compositionally.

Let $\{A_i\}_{i \in I}$ and $\{B_i\}_{i \in I}$ be strongly compatible countable families of [I/O automata](io-automata-and-compatibility.md) with identical external signatures ($\mathrm{in}(A_i) = \mathrm{in}(B_i)$ and $\mathrm{out}(A_i) = \mathrm{out}(B_i)$ for every $i \in I$). Suppose that for every $i \in I$, $f_i \subseteq \mathrm{states}(A_i) \times \mathrm{states}(B_i)$ is a [forward simulation](../forward-and-backward-simulations/forward-simulations-are-sound.md) from $A_i$ to $B_i$.

Define the product relation $f \subseteq \mathrm{states}\bigl(\prod_{i \in I} A_i\bigr) \times \mathrm{states}\bigl(\prod_{i \in I} B_i\bigr)$ by

$$
(\vec s, \vec u) \in f \iff \forall i \in I,\; (s_i, u_i) \in f_i.
$$

Then:

1. **Compositional forward simulation.** $f$ is a forward simulation from $\prod_{i \in I} A_i$ to $\prod_{i \in I} B_i$. (Start-state matching holds coordinatewise; for any step $\vec s \xrightarrow{a} \vec s'$ in $\prod_i A_i$, finite action sharing guarantees that only finitely many components $i$ have $a \in \mathrm{acts}(A_i)$, and private internal steps of each $B_i$ before and after the synchronized action $a$ serialize in $\prod_i B_i$ because $\mathrm{int}(B_i)$ is disjoint from $\mathrm{acts}(B_j)$ for $j \neq i$.)
2. **Trace inclusion.** Consequently $\prod_{i \in I} A_i \le_T \prod_{i \in I} B_i$.

## Depends on

- [Input/output automata, strong compatibility, and parallel composition](io-automata-and-compatibility.md)
- [Forward simulations are sound for trace inclusion](../forward-and-backward-simulations/forward-simulations-are-sound.md)

## Proof depends on

- [Input/output automata, strong compatibility, and parallel composition](io-automata-and-compatibility.md)
- [Forward simulations are sound for trace inclusion](../forward-and-backward-simulations/forward-simulations-are-sound.md)
- [Compositional substitutivity of I/O automaton traces](compositional-substitutivity-of-io-automata-traces.md)

## Sources

- N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Section 8.5.5
- N. A. Lynch and M. R. Tuttle, ["An introduction to input/output automata"](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf), *CWI Quarterly* 2(3):219–246, 1989, Section 5
