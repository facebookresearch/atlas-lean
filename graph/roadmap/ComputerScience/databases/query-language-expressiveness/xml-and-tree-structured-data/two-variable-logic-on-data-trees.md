# Bojanczyk-Muscholl-Schwentick-Segoufin: two-variable logic on data trees is decidable

Satisfiability of two-variable first-order logic over finite data trees is decidable when the tree is accessed only through the child and next-sibling relations and data values only through equality; decidability transfers to formalisms translating into this logic, such as unary key and inclusion constraints.

**Theorem (Bojańczyk, Muscholl, Schwentick and Segoufin, 2009).** A *data tree* is a finite ordered unranked tree whose nodes carry a label from a finite alphabet and a data value from an infinite domain. Let $\mathrm{FO}^2(\sim, +1)$ be the set of first-order sentences with at most two variables over the signature consisting of unary label predicates, the child relation $E_{\downarrow}$ (immediate successor in the tree, not its transitive closure), the next-sibling relation $E_{\rightarrow}$ (immediate successor among siblings), and the binary relation $x \sim y$ meaning that the data values of $x$ and $y$ are equal. Then:

1. satisfiability of $\mathrm{FO}^2(\sim, +1)$ sentences over finite data trees is decidable;
2. consequently, satisfiability and containment are decidable for every query or constraint formalism with an effective translation into $\mathrm{FO}^2(\sim, +1)$; the paper defines such a data-aware fragment of XPath (navigation along the immediate child, parent and sibling steps with restricted data comparisons) and shows that the implication problem for unary key and unary inclusion constraints over data trees is decidable.

The result does not extend automatically to XPath with the transitive descendant or following-sibling axes, which are not definable in $\mathrm{FO}^2(\sim, +1)$, nor to arbitrary joins on data values.

## Expansion

A sentence is first brought into a Scott-type normal form with fresh unary predicates. Its models are abstracted by an automaton model with two components: a tree automaton reading the labelled tree together with an annotation of the nodes, and a second automaton that checks, for each class of nodes sharing a data value, a condition on the annotations within that class. The paper reduces satisfiability to non-emptiness for the particular automata arising from this translation, and proves that non-emptiness decidable by a reduction to a decidable problem for an automaton model on trees with counters that is specific to this construction; this is not a reduction to reachability of general vector addition systems on trees. Containment of translatable formalisms reduces to unsatisfiability of $\varphi \wedge \neg \psi$, and unary keys and inclusion constraints are expressible in $\mathrm{FO}^2(\sim, +1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Data trees and the logic $\mathrm{FO}^2(\sim, +1)$ with immediate child and next-sibling relations, and its Scott-type normal form.
- The two-component automaton model on data trees and the reduction from satisfiability to its non-emptiness.
- The decidable counter-automaton emptiness problem used in the paper's proof.

## Depends on

None.

## Proof depends on

- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Sources

- M. Bojańczyk, A. Muscholl, T. Schwentick and L. Segoufin, "Two-variable logic on data trees and XML reasoning", Journal of the ACM 56(3) (2009), Article 13, [doi:10.1145/1516512.1516515](https://doi.org/10.1145/1516512.1516515) (decidability of FO2 with child, next-sibling and data equality over data trees, and its XPath and constraint corollaries, stated in the abstract).
