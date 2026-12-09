# Lustre: flows, clocks and temporal operators

In the synchronous data-flow language Lustre every variable and expression denotes a flow, a sequence of values paired with a clock that says at which instants of the program's cycle those values are taken.

A Lustre program runs in cycles; the sequence of its cycles is its **basic clock**. A **flow** is a possibly infinite sequence of values of one type together with a **clock**, a sequence of instants: the flow takes its $n$-th value at the $n$-th instant of its clock. A flow on the basic clock takes its $n$-th value at the $n$-th cycle. A boolean flow $B$ defines a slower clock: the instants of $B$'s clock at which $B$ is true. Time is multiform: a physical time base such as "millisecond" is just an input boolean flow.

A program is a set of equations $X = E$, one per non-input variable, read mathematically: $X$ and $E$ have the same sequence of values and the same clock, so equations may be written in any order and $X$ may replace $E$ anywhere (substitution principle). Data operators (arithmetic, boolean, relational, $\mathtt{if\ then\ else}$, imported functions) apply pointwise to operands on the same clock. The four temporal operators are, for $E$ with values $(e_1, e_2, \dots)$:

- $\mathtt{pre}(E)$ has the clock of $E$ and values $(\mathit{nil}, e_1, e_2, \dots)$, where $\mathit{nil}$ is an undefined value (uninitialized memory);
- $E \mathbin{\mathtt{->}} F$, for $F$ with values $(f_1, f_2, \dots)$ on the same clock as $E$, has that clock and values $(e_1, f_2, f_3, \dots)$;
- $E \mathbin{\mathtt{when}} B$, for a boolean $B$ on the clock of $E$, has the clock defined by $B$ and keeps the values of $E$ at the instants where $B$ is true;
- $\mathtt{current}(E)$, for $E$ on the clock defined by a boolean $B$ that is not the basic clock, has the clock of $B$, and at each of its instants the value $E$ had at the last instant at which $B$ was true; before $B$ is first true the definition gives no value.

Nodes are user-defined operators on flows, instantiated functionally; assertions are boolean expressions assumed always true. Examples: $n = 0 \mathbin{\mathtt{->}} \mathtt{pre}(n) + 1$ counts cycles from $0$; a $z^{-1}$ delay of a discrete filter is $0.0 \mathbin{\mathtt{->}} \mathtt{pre}(\cdot)$; and, for the node $\mathtt{COUNTER}$ whose inputs are an initial value, an increment and a reset, and whose output starts at the initial value and at each later instant returns to it if the reset is true and otherwise adds the increment, $\mathtt{COUNTER}((0, 1, \mathit{false}) \mathbin{\mathtt{when}} B)$ counts only when $B$ is true, because the basic clock of a node is defined by its inputs, here the clock defined by $B$; it differs from $\mathtt{COUNTER}(0, 1, \mathit{false}) \mathbin{\mathtt{when}} B$, which samples a basic-clock counter.

The value sequences of flows are compared in the prefix order of Kahn's stream semantics, in which a system of equations means its least solution.

## Depends on

- [Streams and the prefix order](../../concurrent-systems-and-protocols/kahn-process-networks/streams-and-the-prefix-order.md)

## Proof depends on

None.

## Sources

- [N. Halbwachs, P. Caspi, P. Raymond and D. Pilaud, "The synchronous data flow programming language LUSTRE", *Proceedings of the IEEE* 79(9):1305–1320, 1991](https://doi.org/10.1109/5.97300): Section II.A (flows, clocks, the basic clock, clocks defined by boolean flows, multiform time; Tables 1–2), Section II.B (equations and the substitution principle; data operators; $\mathtt{pre}$, $\mathtt{->}$, $\mathtt{when}$, $\mathtt{current}$; assertions), Section II.C (nodes, the COUNTER examples) and Section II.D (filters as $0.0 \mathbin{\mathtt{->}} \mathtt{pre}(\cdot)$), pp. 1306–1308; Section III.A, which reads equations in the sense of Kahn as least solutions in the prefix ordering of sequences
- [N. Halbwachs, P. Caspi, P. Raymond and D. Pilaud, "The synchronous data flow programming language LUSTRE", *Proceedings of the IEEE* 79(9):1305–1320, 1991 — readable copy](http://homepage.divms.uiowa.edu/~tinelli/classes/181/Fall15/Papers/Halb91.pdf)
