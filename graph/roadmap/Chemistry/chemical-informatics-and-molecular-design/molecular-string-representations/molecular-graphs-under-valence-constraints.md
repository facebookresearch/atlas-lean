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

Here the inclusive inequality is the definition; an explicit degree equal to its budget is allowed.

## Remarks

Lo et al. (§3) use a finite universe of atom types. For a SMILES string obeying those valences, they write that every atom $A$ of it has no more than $\nu(\mathrm{type}(A))$ explicit bonds inside the string; the bound can be strict when some hydrogen atoms are implicit. Their normal-valence usage of *semantically valid* requires valid syntax and a graph that conforms to the usual valences of chemistry. The formal predicate above instead tests whatever budget $\nu$ has been chosen; it does not require that $\nu$ describe normal chemical valences or that the graph be chemically stable. For example, a carbon center with five single bonds satisfies its own bound for a budget of five, but fails the bound of four in the source’s Eq. (1). The other vertices must also meet their own bounds for the whole graph to be admissible. Syntactic validity is a separate property of a string denoting the graph.

Bond orders, explicit degrees and budgets are dimensionless counts. The [empty graph is admissible](is-admissible-of-is-empty.md), and in an admissible graph [zero budget forces isolation](is-isolated-of-budget-zero.md). No constant budget $c \in \mathbb{N}_0$ makes every graph admissible: a [star with $c+1$ single bonds](exists-not-is-admissible-const.md) spends $c+1$ at its center. One atom type suffices for that witness.

Under a convention that permits implicit hydrogen atoms of budget one, [valence saturation](saturate-explicit-degree.md) is a separate operation on an admissible graph, not a prerequisite for testing admissibility.

The values $\nu(\mathrm{C}) = 4$, $\nu(\mathrm{N}) = 3$, $\nu(\mathrm{O}) = 2$, $\nu(\mathrm{F}) = 1$ are the plausible setting the source displays as an example, not a complete constraint table; the definition is parametric in $\nu$.

## Sources

- Alston Lo et al., [*Recent advances in the Self-Referencing Embedded Strings (SELFIES) library*](https://doi.org/10.1039/d3dd00044c), *Digital Discovery* 2 (2023), 897–908, §3: the finite atom-type universe, adjustable constraint function, explicit-bond inequality and distinction from normal valences; Eq. (1) gives example default budgets.
- Mario Krenn, Florian Häse, AkshatKumar Nigam, Pascal Friederich and Alán Aspuru-Guzik, *Self-referencing embedded strings (SELFIES): A 100% robust molecular string representation*, Machine Learning: Science and Technology 1 (2020) 045024, Section 1. DOI [10.1088/2632-2153/aba947](https://doi.org/10.1088/2632-2153/aba947).
