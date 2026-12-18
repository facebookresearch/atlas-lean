# Unit propagation at the output of a monotone circuit

Let $S$ be a binary monotone Boolean circuit with a non-input output gate, $F$ its Tseitin gate encoding, and $z$ the variable for that gate. Let $I$ be any partial assignment to its inputs $x_i$, with no gate variable set externally. Define a total circuit input $b$ by $b_i=0$ if $I$ sets $x_i$ false and $b_i=1$ otherwise. Unit propagation on $F$ under $I$ forces $z$ false if and only if $S(b)=0$.

## Depends on

- [Tseitin encoding of a binary monotone circuit](tseitin-gate-encoding.md)
- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [Tseitin propagation on a complete input](complete-input-evaluation.md)

## Proof sketch

The paper compares $I$ with the completion that sets every unset input true. Correctness of the gate clauses on a complete input gives the forward implication. For the reverse implication, the gates still unset after propagation take value true under this completion: the circuit uses only AND and OR. An output not forced false would therefore have value true on $b$. Since $b$ is the greatest completion of $I$, Corollary 1 expresses the same test another way: propagation forces $z$ false exactly when every completion has output zero.

## Example

In the authors' Figure 1, the circuit $(x_1\lor x_2)\land(x_1\lor\neg x_2)$ computes a monotone function but contains a negation. With $x_1$ false and $x_2$ unset, the greatest completion gives output zero, yet no gate clause becomes unit. The hypothesis concerns the gates, not just the function they compute.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Lemma 1, Corollary 1, and Example 3 with Figure 1, p. 415.
