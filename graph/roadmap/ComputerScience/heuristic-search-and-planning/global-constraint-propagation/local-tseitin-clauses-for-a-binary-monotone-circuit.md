# Local Tseitin clauses for a binary monotone circuit

Let a nonempty flat Boolean circuit consist of input gates and AND and OR gates with at most two arguments each. Each argument refers to a strictly earlier gate. Give every gate reading input bit $b_{i,j}$ the same variable $x_{i,j}$ for that bit. Give each other gate its own fresh Boolean variable.

The local Tseitin encoding is the conjunction of the following clauses. Input gates contribute no clauses. For a binary gate with variable $h$ and argument variables $a,b$, use both directions of the gate equivalence:

- For $h=a\land b$, use $\neg h\lor a$, $\neg h\lor b$ and $h\lor\neg a\lor\neg b$.
- For $h=a\lor b$, use $\neg h\lor a\lor b$, $h\lor\neg a$ and $h\lor\neg b$.

A unary AND or OR copies its argument $a$ using $\neg h\lor a$ and $h\lor\neg a$. An AND with no arguments contributes the unit clause $h$, and an OR with no arguments contributes the unit clause $\neg h$.

For the variable $h$ of the last gate, even if it is an input gate, introduce a separate fresh output variable $z$ and add

$$
(\neg z\lor h)\land(z\lor\neg h).
$$

Neither output polarity is asserted. Count size by literal occurrences, including repeated arguments: the gate clauses contribute zero, one, four or seven occurrences per gate, and the output clauses contribute four more.

## Depends on

- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)
- [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)
- [Tseitin clauses for a conjunction](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/tseitin-transformation/and-clauses.md)
- [Tseitin clauses for a disjunction](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/tseitin-transformation/or-clauses.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: the Tseitin encoding (Definition 6), Lemma 1, Corollary 1 and Example 3 of §4 (not read; unverified).
