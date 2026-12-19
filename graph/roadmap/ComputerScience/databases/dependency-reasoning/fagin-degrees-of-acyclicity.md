# Fagin: degrees of acyclicity for hypergraphs and database schemes

Fagin compared three notions of acyclicity for hypergraphs and database schemes, proved that gamma-acyclicity implies beta-acyclicity, which implies alpha-acyclicity, with both implications strict, and characterized beta-acyclicity as hereditary alpha-acyclicity.

**Theorem (Fagin, 1983).** Let $H = (V, E)$ be a finite hypergraph with nonempty edges. $H$ is *$\alpha$-acyclic* if repeatedly deleting a vertex that belongs to at most one edge and deleting an edge contained in another edge reduces $H$ to the empty hypergraph. $H$ is *$\beta$-acyclic* if for every nonempty $F \subseteq E$ the hypergraph $(\bigcup F, F)$ is $\alpha$-acyclic. A *$\beta$-cycle* is a sequence $(S_1, x_1, S_2, x_2, \dots, S_m, x_m)$ with $m \ge 3$, distinct edges $S_1, \dots, S_m$ and distinct vertices $x_1, \dots, x_m$, such that, for every $i$ (indices modulo $m$), $x_i \in S_i \cap S_{i+1}$ and $x_i$ belongs to no edge $S_j$ of the cycle with $j \notin \{i, i+1\}$; edges of $H$ outside the cycle are not constrained. A *$\gamma$-cycle* is defined in the same way except that the condition that $x_i$ lies in no other edge of the cycle is required only for $1 \le i < m$. $H$ is *$\gamma$-acyclic* if it has no $\gamma$-cycle. Then:

1. $H$ is $\beta$-acyclic if and only if it has no $\beta$-cycle;
2. every $\gamma$-acyclic hypergraph is $\beta$-acyclic and every $\beta$-acyclic hypergraph is $\alpha$-acyclic;
3. neither converse holds: $\{\{a,b,c\}, \{a,b\}, \{b,c\}, \{a,c\}\}$ is $\alpha$-acyclic but not $\beta$-acyclic, and $\{\{a,b,c\}, \{a,b\}, \{b,c\}\}$ is $\beta$-acyclic but not $\gamma$-acyclic.

## Expansion

Item 1 is Fagin's characterization: a $\beta$-cycle spans a partial hypergraph that is not $\alpha$-acyclic, and conversely a minimal non-$\alpha$-acyclic partial hypergraph contains a cycle whose edges and connecting vertices satisfy the cycle-relative conditions. Item 2: a $\beta$-cycle is in particular a $\gamma$-cycle, and $\beta$-acyclicity applied to $F = E$ gives $\alpha$-acyclicity. For item 3, the first hypergraph reduces to nothing (each two-element edge is contained in $\{a, b, c\}$), but $(\{a,b\}, b, \{b,c\}, c, \{a,c\}, a)$ is a $\beta$-cycle, since each connecting vertex avoids the third edge of the cycle (the large edge is not in the cycle and is not constrained); equivalently its three two-element edges form a triangle, which is not $\alpha$-acyclic. For the second hypergraph every partial hypergraph is $\alpha$-acyclic (any two of the edges reduce, and with $\{a, b, c\}$ present the other edges are contained in it), while $(\{a,b\}, a, \{a,b,c\}, c, \{b,c\}, b)$ is a $\gamma$-cycle: $a$ avoids $\{b,c\}$, $c$ avoids $\{a,b\}$, and the last vertex $b$ is exempt.

Key unstated prerequisites needed before this node is ready for formalization:

- Alpha-acyclicity of hypergraphs via the vertex and edge deletion reduction.
- Beta- and gamma-cycles with conditions relative to the chosen cycle edges.
- Partial hypergraphs and the minimal non-alpha-acyclic obstructions.

## Depends on

- [Characterizations of acyclic database schemas](../join-processing/characterizations-of-acyclic-database-schemas.md)

## Proof depends on

- [Characterizations of acyclic database schemas](../join-processing/characterizations-of-acyclic-database-schemas.md)

## Sources

- R. Fagin, "Degrees of acyclicity for hypergraphs and relational database schemes", Journal of the ACM 30(3) (1983), pp. 514–550, [doi:10.1145/2402.322390](https://doi.org/10.1145/2402.322390) (definitions of alpha-, beta- and gamma-acyclicity, the implications between them and the characterization of beta-acyclicity).
