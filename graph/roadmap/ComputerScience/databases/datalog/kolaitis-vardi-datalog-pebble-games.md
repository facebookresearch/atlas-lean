# Kolaitis-Vardi: Datalog and existential k-pebble games

Datalog programs with k variables per rule define queries expressible in the existential positive k-variable infinitary logic, whose equivalence is captured by the existential k-pebble game; a Duplicator win for every k therefore proves that a query is not definable in Datalog.

**Theorem (Kolaitis and Vardi, 1995).** Let $\exists L^k_{\infty\omega}$ be the existential positive fragment of the infinitary logic with $k$ variables: formulas are built from atomic formulas and equalities by arbitrary (possibly infinite) conjunctions and disjunctions and existential quantification, using only the variables $x_1, \dots, x_k$, which may be requantified; every formula, even an infinitely long one, has its free variables among $x_1, \dots, x_k$. For finite structures $\mathfrak{A}, \mathfrak{B}$ over the same signature:

1. every query defined by a Datalog program whose rules each have at most $k$ distinct variables is definable in $\exists L^k_{\infty\omega}$;
2. the Duplicator has a winning strategy in the existential $k$-pebble game on $(\mathfrak{A}, \mathfrak{B})$ if and only if every $\exists L^k_{\infty\omega}$ sentence true in $\mathfrak{A}$ is true in $\mathfrak{B}$ (preservation from $\mathfrak A$ to $\mathfrak B$, not equivalence).

Consequently, a Boolean query $Q$ is not definable in Datalog whenever for every $k$ there are finite structures $\mathfrak{A} \in Q$ and $\mathfrak{B} \notin Q$ such that the Duplicator wins the existential $k$-pebble game on $(\mathfrak{A}, \mathfrak{B})$.

## Expansion

Item 1 unfolds the stages of the bottom-up evaluation: each stage of an intensional predicate is an existential positive formula reusing the $k$ rule variables, and the fixpoint is the infinitary disjunction of the stages. Item 2 is an Ehrenfeucht–Fraïssé argument: in the existential game the Spoiler places pebbles only on $\mathfrak{A}$ and the Duplicator must answer in $\mathfrak{B}$ preserving atomic facts (a partial homomorphism), and winning strategies correspond to families of partial homomorphisms with the forth property, which preserve exactly the $\exists L^k_{\infty\omega}$ formulas.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax and semantics of the infinitary logic $L^k_{\infty\omega}$ and its existential positive fragment.
- The existential $k$-pebble game and its characterization by families of partial homomorphisms with the forth property.
- Unfolding of Datalog stages into existential positive formulas with $k$ variables.

## Depends on

- [Datalog queries are equivalent to infinitary unions of conjunctive queries](homomorphism-preservation-and-containment/datalog-queries-are-equivalent-to-infinitary-ucqs.md)
- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)

## Proof depends on

- [Datalog queries are equivalent to infinitary unions of conjunctive queries](homomorphism-preservation-and-containment/datalog-queries-are-equivalent-to-infinitary-ucqs.md)
- [Datalog queries are preserved under homomorphisms](homomorphism-preservation-and-containment/datalog-queries-are-preserved-under-homomorphisms.md)
- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)

## Sources

- P. G. Kolaitis and M. Y. Vardi, "On the expressive power of Datalog: tools and a case study", Journal of Computer and System Sciences 51(1) (1995), pp. 110–134, [doi:10.1006/jcss.1995.1055](https://doi.org/10.1006/jcss.1995.1055) (the translation of Datalog into existential positive infinitary logic and the existential pebble game characterization).
