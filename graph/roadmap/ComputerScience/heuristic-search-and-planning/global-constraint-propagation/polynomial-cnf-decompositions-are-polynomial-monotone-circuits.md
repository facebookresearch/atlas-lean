# Polynomial CNF decompositions are polynomial monotone circuits

A family of consistency checkers of global constraints has CNF decompositions of polynomial size, propagated by unit propagation, exactly when it has monotone Boolean circuits of polynomial size. A decomposition of a propagator yields one of its induced checker, so polynomial-size decompositions of domain consistency propagators give polynomial-size monotone circuits for satisfiability of the constraint.

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md), including the checker induced by a propagator, and read a consistency checker $f_C$ as the monotone Boolean function of the characteristic vector $(b_{i,j})$ of the domain. For a family $\mathcal F$ of checkers, each on its own instance with $|\mathbf x|$ initial literals, say $\mathcal F$ has polynomial-size decompositions (circuits) if one polynomial $p$ bounds, for every member, the size of some decomposition (circuit) of that member by $p(|\mathbf x|)$. Circuits are [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) on the inputs $b_{i,j}$: AND and OR gates of any fan-in, the AND and OR gates with an empty argument list giving the constants 1 and 0; a circuit computes $f_C$ when, under the [evaluation of flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md), its last gate has the value of $f_C$ on every input, and its size is its number of gates, input gates included.

1. A CNF decomposition $C_P$ of a propagator $f_P$, given in 3-CNF, converts in polynomial time into a CNF decomposition of size $O(|C_P|)$ of the checker induced by $f_P$.
2. A family of consistency checkers has polynomial-size CNF decompositions if and only if it has polynomial-size monotone circuits.
3. Consequently, if a family of domain consistency propagators has polynomial-size CNF decompositions, then the induced checkers, which decide whether the constraint has a solution in the current domain, have polynomial-size monotone circuits.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md): the objects being compared and the induced checker.
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md): circuits with AND and OR gates only.
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md): gates refer only to earlier gates.
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md): the gate values, and the last gate as output.

## Proof depends on

- [A CNF decomposition of a propagator gives one of its induced checker](propagator-decompositions-give-checker-decompositions.md), for item 1 and, with the conversion to 3-CNF in its remark, for item 3
- [Fan-in two form of monotone flat circuits](fan-in-two-form-of-monotone-flat-circuits.md), to pass to circuits of fan-in at most two
- [Monotone circuits give CNF decompositions of consistency checkers](monotone-circuits-give-checker-decompositions.md), for circuits to clauses in item 2
- [CNF decompositions of consistency checkers give monotone circuits](checker-decompositions-give-monotone-circuits.md), for clauses to circuits in item 2

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76). Theorem 1 with its footnote on 3-CNF, Theorem 2 (CNF decompositions versus monotone circuits), the Tseitin encoding (Definition 6), Example 3, and Lemmas 1–4 and Corollaries 1–3 of §4 with their proofs (numbering of the IJCAI version), arXiv:0905.3757v1, [https://arxiv.org/abs/0905.3757v1](https://arxiv.org/abs/0905.3757v1).
