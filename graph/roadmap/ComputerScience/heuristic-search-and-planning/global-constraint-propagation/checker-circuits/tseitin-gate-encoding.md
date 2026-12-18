# Tseitin encoding of a binary monotone circuit

Let $S$ be an acyclic Boolean circuit with input variables and binary AND and OR gates. Its Tseitin gate encoding has a variable for each input and a fresh variable for the output of each non-input gate. If $a,b$ are the variables on the two incoming wires and $g$ is the gate variable, include these clauses:

- For $g=a\land b$: $\neg g\lor a$, $\neg g\lor b$, and $g\lor\neg a\lor\neg b$.
- For $g=a\lor b$: $g\lor\neg a$, $g\lor\neg b$, and $\neg g\lor a\lor b$.

Take the conjunction over the gates. The variable on the circuit's output wire is read as the result; no clause asserts its value.

## Depends on

- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Circuits of fan-in at most two](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [Tseitin clauses for a conjunction](../../../../Logic/propositional-logic/tseitin-transformation/and-clauses.md)
- [Tseitin clauses for a disjunction](../../../../Logic/propositional-logic/tseitin-transformation/or-clauses.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Definition 6, p. 415; the authors credit G. Tseitin for the gate encoding.
