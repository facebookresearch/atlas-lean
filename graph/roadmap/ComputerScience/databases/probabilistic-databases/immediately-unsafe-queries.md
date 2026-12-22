# Immediately unsafe queries

Let $d=\bigvee_{j=1}^{m}c_j$ be a minimized Boolean union of conjunctive queries with $m\ge1$, with distinct names for distinct bound variables. Each $c_j$ is an existentially quantified nonempty conjunction of relational atoms. Assume each $c_j$ is connected: the graph on its atom occurrences joining distinct occurrences that share a variable is connected.

Call $d$ symbol-connected if the graph on $\{1,\ldots,m\}$ joining distinct indices $i,j$ whenever $c_i$ and $c_j$ share a relation symbol is connected. To test for a separator across the disjunction, choose one quantified variable $x_j$ from each $c_j$, put its quantifier first so that $c_j=\exists x_j\,B_j$, and choose a fresh variable $z$. The choice gives a separator if $z$ separates $\exists z\,(\bigvee_{j=1}^{m}B_j[z/x_j])$, where the substitution replaces free occurrences of $x_j$ in $B_j$ without capture.

In this minimized disjunctive form, $d$ is immediately unsafe precisely when it is ranked, is symbol-connected, has at least one variable occurring in its atoms, and admits no such separator.

## Depends on

- [Ranked queries](ranked-queries.md)
- [Separator variables for Boolean queries](separator-variables.md)
- [Minimizations and cores of unions of conjunctive queries](../conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-unions-of-conjunctive-queries.md)

## Proof depends on

None.

## Sources

- N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of conjunctive queries", Journal of the ACM 59(6), Article 30 (2012), authors' copy https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf, Section 4.1, Definition 4.4 and footnote 4; Section 3, Definitions 3.2 and 3.4.
