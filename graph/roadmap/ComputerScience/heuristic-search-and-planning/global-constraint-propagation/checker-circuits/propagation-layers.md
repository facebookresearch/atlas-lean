# Layers of the unit-propagation circuit

The construction starts from a CNF decomposition of a consistency checker and uses a clause form with one negative non-input literal per retained clause. It represents a false input by $0$ and an unset input by $1$. Specify the gates for one breadth-first propagation round, the invariant across rounds, and a polynomial layer budget that reaches the output $z$. The budget must distinguish the auxiliary variables from the designated output.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)
- [Well-formed flat circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [Clause normalization on failure derivations](failure-clause-normal-form.md)

## Construction to account for

A clause with negative literal $\neg y$ has an OR gate on the inputs for its positive literals. Positive input variables use the domain bits; positive non-input variables read the preceding layer. The variable gate for $y$ is the AND of the clause gates that can force it false. Thus the intended value $0$ means that at least one such clause has fired. The proof proceeds by induction on the rounds. It omits clause gates with unavailable premises and omits unavailable inputs of variable gates. A full expansion should specify the first layer and how the final output is read when a gate has no available inputs.

In the authors' Example 4 the five clauses are

$$
(x_1\lor x_2\lor\neg y_1),\quad(x_5\lor x_6\lor\neg y_2),\quad(x_4\lor y_1\lor\neg y_2),
$$

$$
(x_3\lor y_2\lor\neg y_1),\quad(y_1\lor y_2\lor x_7\lor\neg z).
$$

The third and fourth clauses can transmit a deduction from $y_1$ to $y_2$ or from $y_2$ to $y_1$. Figure 2 separates these dependencies by rounds rather than making a circuit with a cycle. The figure shows three layers and omits single-input variable gates.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Lemma 4, its inductive construction, Example 4 and Figure 2, pp. 416–417.
