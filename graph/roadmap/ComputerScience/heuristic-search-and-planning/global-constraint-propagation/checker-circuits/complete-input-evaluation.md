# Tseitin propagation on a complete input

Let $S$ be a binary monotone circuit with a non-input output gate, $F$ its Tseitin gate encoding, and $z$ the variable for that gate. Assign every input of $F$ according to a Boolean vector $b$, leaving all gate variables unset. Unit propagation sets $z$ true if $S(b)=1$ and false if $S(b)=0$.

## Depends on

- [Tseitin encoding of a binary monotone circuit](tseitin-gate-encoding.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, the complete-instantiation property immediately following Definition 6, p. 415.
