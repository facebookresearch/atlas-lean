# Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents

Let $H$ be a multiversion history, as in [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md), let $C(H)$ be its committed projection, the history of the operations of the transactions committed in $H$, and let $\ll$ be a version order for $H$: for each data item $x$, a total order of the versions of $x$ in $H$. Let $\mathrm{MVSG}(H, \ll)$ be the multiversion serialization graph of $H$ and $\ll$, as in [Multiversion serialization graph characterization of one-copy serializability](view-and-multiversion-serializability/multiversion-serialization-graph-characterization-of-1sr.md): its vertices are the transactions committed in $H$; it has an edge $T_j \to T_k$ whenever $T_k$ reads in $C(H)$ a version written by $T_j$, with $j \ne k$; and for every read $r_k[x_j]$ and write $w_i[x_i]$ of $C(H)$ with $i$, $j$ and $k$ distinct, it has an edge $T_i \to T_j$ if $x_i \ll x_j$ and an edge $T_k \to T_i$ if $x_j \ll x_i$.

Suppose that $\mathrm{MVSG}(H, \ll)$ is acyclic, and let $T_{i_1}, \dots, T_{i_m}$ be a topological order of it: a list of the transactions committed in $H$, each once, in which $T_{i_a}$ comes before $T_{i_b}$ whenever the graph has an edge from $T_{i_a}$ to $T_{i_b}$. Let $H_s$ be the serial multiversion history with the operations of $C(H)$ that runs $T_{i_1}, \dots, T_{i_m}$ one after another in this order, the operations of each transaction in their order in $H$. Then:

- $H_s$ is equivalent to $C(H)$: the two histories have the same operations and the same reads-from relation;
- $H_s$ is one-copy serial: whenever a transaction $T_k$ reads in $H_s$ a version of a data item $x$ written by another transaction $T_j$, the transaction $T_j$ comes before $T_k$ in $H_s$, and no transaction between them writes $x$.

## Depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Multiversion serialization graph characterization of one-copy serializability](view-and-multiversion-serializability/multiversion-serialization-graph-characterization-of-1sr.md)

## Proof depends on

- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2: multiversion histories and their committed projections (p. 147); equivalence of multiversion histories and Proposition 5.1 (two multiversion histories over the same transactions are equivalent if and only if they have the same operations, p. 148); the serialization graph of a multiversion history (p. 149); serial and one-copy serial multiversion histories (p. 150); version orders and the multiversion serialization graph (pp. 151–152); and the "if" half of the proof of Theorem 5.4, which takes the serial multiversion history in a topological order of an acyclic multiversion serialization graph, shows that it is equivalent to the committed projection by Proposition 5.1, and shows that it is one-copy serial (pp. 152–153). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf>
