# Fan-in two form of monotone flat circuits

Let $\mathcal C$ be a [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) with $g \ge 1$ gates, AND and OR gates
of any fan-in being allowed. Then there is a well-formed monotone flat circuit of [fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md), with at most $g^2$ gates, whose last gate has, under the
[evaluation of flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md), the same value as the last gate of $\mathcal C$ on every input.

So polynomial size means the same for circuits of bounded and of unbounded fan-in.

## Expansion

A good expansion states:

- removing repeated arguments of the AND and OR gates of a flat circuit changes no gate value;
- a gate with $k\ge3$ distinct arguments has the value of the last gate of a chain of $k-1$ binary gates of the same kind;
- the circuit that replaces each such gate by its chain, with its references renumbered, is well-formed and monotone and has at most $g^2$ gates.

## Depends on

- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)

## Proof depends on

None.

## Sources

The linked pages give the definitions of flat circuits, their evaluation and their fan-in. The result is derived here.
