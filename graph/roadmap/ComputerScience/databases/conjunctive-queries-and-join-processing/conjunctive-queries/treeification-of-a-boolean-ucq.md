# Treeification of a Boolean union of conjunctive queries

Fix a finite relational signature $\tau$ (without individual constants).

- A *Boolean conjunctive query* (BCQ) over $\tau$ is the existential closure $Q = \exists \bar x\,\bigwedge_{j=1}^m \alpha_j$ of a nonempty finite conjunction of positive relational $\tau$-atoms, where $\bar x$ consists precisely of the variables occurring in $\alpha_1, \dots, \alpha_m$ (no vacuous binders). Its *associated $\tau$-structure* (also written $Q$) has the set of variables in $\bar x$ as domain and the atoms $\alpha_j$ as facts. Its *atom count* $m(Q)$ is the number of distinct atoms in its body, while its *size* $|Q|$ is its length as a formula. A BCQ $Q$ is *acyclic* if its associated $\tau$-structure is acyclic.
- A *union of Boolean conjunctive queries* (UCQ) over $\tau$ is a finite disjunction $q = \bigvee_i Q_i$ of BCQs over $\tau$. Its *size* $|q|$ is its length as a formula, and its *height* is $h = \max_i |Q_i|$ (the maximum formula length of its disjuncts).
- For a BCQ $Q$ over $\tau$ with atom count $m(Q)$, its *treeification* $\chi_\tau Q$ in signature $\tau$ is the finite disjunction of all acyclic BCQs $T$ over $\tau$ (one representative per class up to variable renaming and reordering or deduplication of body atoms, with no vacuous binders) having atom count at most $3 m(Q)$ such that $T \models Q$ (every $\tau$-structure satisfying $T$ satisfies $Q$). For a UCQ $q = \bigvee_i Q_i$ over $\tau$, its *treeification* is $\chi_\tau q = \bigvee_i \chi_\tau Q_i$.

## Depends on

- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 2.3 (p. 11).
