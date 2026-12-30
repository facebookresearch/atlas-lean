# Monotone circuits give CNF decompositions of consistency checkers

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). Let $f_C$ be a consistency checker, read as a monotone Boolean function of the characteristic vector $(b_{i,j})$ of the domain, and
suppose that a [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) of [fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md) with $g$ gates
computes $f_C$. Then the Tseitin clauses of the circuit form a CNF decomposition of $f_C$ with $O(g)$ literal occurrences. In these clauses, every input gate
reading $b_{i,j}$ is identified with the variable $x_{i,j}$, every other gate gets a fresh auxiliary variable, and a fresh output variable $z$ is tied to the last gate
$h$ by $\neg z \vee h$ and $z \vee \neg h$.

For a partial instantiation that sets some $x_{i,j}$ false, unit propagation forces $z$ false exactly when the circuit outputs $0$ on the vector with $b_{i,j} = 0$ for these
literals and $1$ elsewhere. Monotonicity is what lets the unset inputs behave as $1$; the statement fails for circuits that are not monotone.

## Expansion

A good expansion checks the statement against Lemma 1, Corollary 1 and Example 3 of the source below, and then states:

- the Tseitin clauses of a flat circuit of fan-in at most two, for gates with two, one and no arguments, and their number of literal occurrences;
- on these clauses, unit propagation from a partial instantiation of the inputs computes the three-valued evaluation of the circuit, and it never forces an
  input nor produces the empty clause;
- for a monotone circuit and an instantiation that only sets inputs false, a gate is forced false exactly when it has the value $0$ with every unset input read
  as $1$;
- a circuit that is not monotone for which the last statement fails.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)

## Proof depends on

- [Tseitin clauses for a conjunction](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/tseitin-transformation/and-clauses.md)
- [Tseitin clauses for a disjunction](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/tseitin-transformation/or-clauses.md)

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: the Tseitin encoding (Definition 6), Lemma 1, Corollary 1 and Example 3 of §4 (not read; unverified).
