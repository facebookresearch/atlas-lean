# Encoding Downward Algebra expressions by SPARQL patterns

An RDF graph $G$ represents the binary relation $J=\{(s,o):\exists p,\ (s,p,o)\in G\}$. For each Downward Algebra expression $e$ there is a $\mathrm{SPARQL}(\neg\mathrm{bound})$ pattern $P_e$ with two distinct fixed variables $?x,?y$. Every answer to $P_e$ on every graph binds both variables. For every relation $J$ and graph $G$ representing it,

$$
e(J)=\{(\mu(?x),\mu(?y)):\mu\in[\![P_e]\!]_G\}.
$$

## Proof sketch

Translate $R$ as $(?x,?z,?y)$, and union as UNION. Rename auxiliary variables apart in the operands. For composition, rename the left output and the right input to a common fresh variable and join by AND. For difference, use the negated-bound construction on operands sharing only $?x$ and $?y$.

## Depends on

- [Finite satisfiability in the Downward Algebra](finite-satisfiability-in-the-downward-algebra.md)
- [Finite RDF graphs](finite-rdf-graphs.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)

## Proof depends on

- [Expressing difference with a negated bound test](minus-by-negated-bound.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.2, Lemma 17, pp. 415–416.
