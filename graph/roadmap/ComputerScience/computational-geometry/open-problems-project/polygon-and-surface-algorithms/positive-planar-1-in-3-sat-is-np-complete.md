# Positive planar 1-in-3-SAT is NP-complete

An instance consists of a finite collection $\Phi$ of clauses, each containing exactly three distinct unnegated Boolean variables, together with a planar rectilinear embedding of its incidence graph $G(\Phi)$. This graph has one vertex for each variable and one for each clause, and a variable vertex is adjacent to a clause vertex exactly when the variable occurs in that clause. In the embedding, the variable vertices lie on a common horizontal line and each clause is drawn above or below that line, with its three incidence edges routed by horizontal and vertical segments without crossings.

The decision question is whether there is an assignment of a value from $\{0,1\}$ to each variable such that the three values in every clause sum to $1$. This decision problem is NP-complete under polynomial-time many-one reductions.

## Depends on

- Planar rectilinear embeddings of bipartite graphs.
- The class $\mathrm{NP}$ and polynomial-time many-one reductions.

## Proof depends on

- Polynomial-time verification of the supplied rectilinear embedding and of the exactly-one condition in every clause.
- NP-completeness of planar 3-SAT in the rectilinear input form used in §3, and the clause replacements in the proof of Proposition 3.3. The replacements use exactly-one clauses to enforce equality and inequality, preserve a rectilinear planar embedding, and preserve satisfiability in both directions.

## Sources

- Wolfgang Mulzer and Günter Rote, [*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008), [revised technical report](https://arxiv.org/pdf/cs/0601002), §3, Definition 3.1, p. 6, and Definition 3.2 and Proposition 3.3, pp. 8–10.
