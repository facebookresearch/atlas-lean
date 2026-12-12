# Graphical models of separation logic

A *graphical model of separation logic* instantiates a separation algebra whose states are labeled directed graphs (such as pointer graphs, event structures, or communication networks) combined by disjoint union, interpreting separating conjunction as graph decomposition into disjoint subgraphs.

Fix a set of node labels $L_V$ and edge labels $L_E$, and let $\mathcal{G}$ be the set of finite labeled directed graphs $G = (V, E, \lambda_V, \lambda_E)$ with $E \subseteq V \times L_E \times V$. Two graphs $G_1 = (V_1, E_1, \dots)$ and $G_2 = (V_2, E_2, \dots)$ are *vertex-disjoint* ($G_1 \# G_2$) if $V_1 \cap V_2 = \emptyset$, in which case their composition $G_1 \bullet G_2$ is their disjoint union $(V_1 \cup V_2, E_1 \cup E_2, \lambda_{V_1} \cup \lambda_{V_2}, \lambda_{E_1} \cup \lambda_{E_2})$. With the empty graph $G_\emptyset = (\emptyset, \emptyset)$ as unit, $(\mathcal{G}, \bullet, G_\emptyset)$ is a cancellative partial commutative monoid—hence a separation algebra.

More generally, *interface graphs* and *event graphs* allow shared boundary vertices or ordering edges between components while keeping internal events disjoint, interpreting sequential composition via causal precedence edges and parallel composition via disjoint juxtaposition. Predicates over $\mathcal{G}$ therefore inherit separating conjunction $\ast$, separating implication $-\mkern-6mu\ast$, and abstract separation logic rules automatically.

## Depends on

- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Proof depends on

None.

## Sources

- C. A. R. Hoare, B. Möller, G. Struth and I. Wehrman, "Concurrent Kleene Algebra and its Foundations", *Journal of Logic and Algebraic Programming* 80(6), 2011, pp. 266–296, [DOI 10.1016/j.jlap.2011.04.005](https://doi.org/10.1016/j.jlap.2011.04.005), Sections 3 and 7.
- J. C. Reynolds, "Separation Logic: A Logic for Shared Mutable Data Structures", *Proceedings of LICS 2002*, IEEE, 2002, pp. 55–74, [DOI 10.1109/LICS.2002.1029817](https://doi.org/10.1109/LICS.2002.1029817), Section 2.
