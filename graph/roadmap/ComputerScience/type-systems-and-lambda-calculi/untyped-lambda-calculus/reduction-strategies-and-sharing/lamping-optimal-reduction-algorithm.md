# Lamping: an algorithm for optimal lambda reduction

Sharing graphs with explicit duplication and bracket nodes implement family reduction: one graph interaction contracts an entire family of redexes, and the read-back of the resulting graph is the normal form of the original term.

**Theorem (Lamping, 1990).** Let lambda terms be translated into sharing graphs whose nodes are application, abstraction, fan-in and fan-out duplicators, and bracket and croissant nodes recording sharing levels, and let graph reduction consist of the beta interaction between an application and an abstraction node together with the duplicator and bracket propagation rules. Then graph reduction is correct and optimal: for every lambda term $M$ the graph reduction of its translation terminates if and only if $M$ has a normal form, the read-back of the final graph is the normal form of $M$, and each beta interaction in the graph corresponds to the contraction of one complete Lévy family of redexes of $M$, so no beta interaction duplicates work already performed.

## Expansion

A formalization needs the syntax of sharing graphs with levels, the translation of lambda terms into graphs, and the interaction rules, presented as a rewriting system on graphs. Correctness is proved by a read-back function from graphs to lambda terms (defined on graphs in which duplicators are properly paired) together with a simulation lemma: each beta interaction corresponds to a family contraction in the labelled calculus, and each duplicator rule leaves the read-back unchanged.

Optimality is then the statement that the number of beta interactions equals the number of family steps in the labelled calculus, which is proved by transporting the labels of the labelled calculus onto the nodes of the graph and checking that the interaction rules preserve them.

Key unstated prerequisites needed before this node is ready for formalization:

- Sharing graphs with levels, their well-formedness condition, and the read-back function to lambda terms.
- Simulation of one graph beta interaction by one family contraction in the labelled calculus.
- Confluence and termination properties of the duplicator and bracket propagation rules.

## Depends on

- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)

## Proof depends on

- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)
- [The finite developments theorem](../solvability-and-bohm-s-theorem/finite-developments-theorem.md)

## Sources

- J. Lamping, An algorithm for optimal lambda calculus reduction, Proceedings of the 17th ACM Symposium on Principles of Programming Languages (1990), 16–30, [https://doi.org/10.1145/96709.96711](https://doi.org/10.1145/96709.96711) (main theorem).
