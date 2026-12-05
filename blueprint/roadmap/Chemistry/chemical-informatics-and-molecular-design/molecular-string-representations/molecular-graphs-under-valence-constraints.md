# Molecular graphs under valence constraints

A molecular graph is a finite simple graph whose vertices carry atom types and whose edges carry a bond order in $\{1,2,3\}$. A constraint function assigns each atom type a bond budget, and the graph is admissible when no vertex spends more than its budget.

Fix a set $\mathcal{A}$ of atom types (the source takes a finite universe; the definition needs no finiteness) and a constraint function

$$
\nu \colon \mathcal{A} \to \mathbb{N}_0 , \qquad \mathbb{N}_0 = \mathbb{N} \cup \{0\} .
$$

A *molecular graph* over $\mathcal{A}$ is a triple $G = (V, E, \mathrm{type})$ with $V$ finite, $\mathrm{type} \colon V \to \mathcal{A}$, and $E$ a set of unordered pairs $\{u,v\}$, $u \neq v$, each pair carrying one bond order $d(\{u,v\}) \in \{1,2,3\}$. Two atoms are joined by at most one edge, whose order records the bond multiplicity; this is the model the ring-closure rule of this chapter updates, where an existing bond is promoted rather than duplicated. The *explicit degree* of a vertex is

$$
b(v) = \sum_{e \in E,\; v \in e} d(e) .
$$

The graph is *$\nu$-admissible* when

$$
b(v) \le \nu(\mathrm{type}(v)) \qquad \text{for every } v \in V .
$$

Three notions are kept apart. $\nu$-admissibility is the arithmetic condition just stated; chemical stability is not implied by it, and syntactic validity of a string that denotes the graph is a property of the string, not of the graph. Following the source's terminology, a SMILES string is *semantically valid* when it is syntactically valid and the graph it denotes is $\nu$-admissible.

Bond orders, explicit degrees and budgets are dimensionless counts. The [empty graph is admissible](is-admissible-of-is-empty.md), and in an admissible graph [zero budget forces isolation](is-isolated-of-budget-zero.md). For any constant budget $c\in\mathbb{N}_0$ and a nonempty atom-type set, a [star with $c+1$ single bonds](exists-not-is-admissible-const.md) exceeds that budget at its center. Equality with the budget is allowed.

Under a convention that permits implicit hydrogen atoms of budget one, [valence saturation](saturate-explicit-degree.md) is a separate operation on an admissible graph, not a prerequisite for testing admissibility.

The values $\nu(\mathrm{C}) = 4$, $\nu(\mathrm{N}) = 3$, $\nu(\mathrm{O}) = 2$, $\nu(\mathrm{F}) = 1$ are the plausible setting the source displays as an example, not a complete constraint table; the definition is parametric in $\nu$.

## Sources

- Alston Lo, Robert Pollice, AkshatKumar Nigam, Andrew D. White, Mario Krenn and Alán Aspuru-Guzik, *Recent advances in the Self-Referencing Embedded Strings (SELFIES) library*, Digital Discovery 2 (2023) 897–908, Section 3: “we call a SMILES string semantically valid if it is syntactically valid and represents a molecular graph that obeys normal chemical valences”, the constraint function $\nu$ with “an atom $A$ must assume $\nu(\mathrm{type}(A))$ incident bonds in total”, the “possibly-strict inequality” for explicit bonds, and Eq. (1), the default $\nu(\mathrm{C}) = 4$, $\nu(\mathrm{N}) = 3$, $\nu(\mathrm{O}) = 2$, $\nu(\mathrm{F}) = 1$, called “a plausible setting” and the library default. DOI [10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c), PMC10408573.
- Mario Krenn, Florian Häse, AkshatKumar Nigam, Pascal Friederich and Alán Aspuru-Guzik, *Self-referencing embedded strings (SELFIES): A 100% robust molecular string representation*, Machine Learning: Science and Technology 1 (2020) 045024, Section 1. DOI [10.1088/2632-2153/aba947](https://doi.org/10.1088/2632-2153/aba947).
