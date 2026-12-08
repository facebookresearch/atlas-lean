# Papadimitriou's polygraph characterization of view serializability

A schedule of standard transactions is view serializable if and only if its associated polygraph—combining fixed reads-from arcs with disjunctive choice pairs for intervening writes—admits an acyclic realization.

A *polygraph* is a triple $P = (V, A, C)$ where $(V, A)$ is a finite directed graph and $C \subseteq V^3$ is a set of *bipoles* (choice pairs) $(u, v, w)$ with $u, v, w$ pairwise distinct and $(u, v) \in A$. A directed graph $G = (V, A')$ is *compatible* with $P$ if $A \subseteq A'$ and for every bipole $(u, v, w) \in C$, $A'$ contains either $(w, u)$ or $(v, w)$. A polygraph $P$ is *acyclic* if it admits at least one acyclic compatible directed graph.

Given a finite schedule $S$ over committed standard transactions $\mathcal{T}$ (each reading and writing each item at most once, with no read after an own write, augmented with $T_0$ and $T_\infty$), its *schedule polygraph* $P(S) = (V, A, C)$ has vertex set $V = \mathcal{T} \cup \{T_0, T_\infty\}$ and:

- fixed arcs $(T_0, T_i)$ and $(T_i, T_\infty)$ for every $T_i \in \mathcal{T}$, plus $(T_i, T_j) \in A$ whenever $(T_i, x, T_j) \in \mathrm{RF}(S)$ ($i \ne j$) for some item $x$ (including final writes $(T_i, x, T_\infty)$);
- for every triple $(T_i, x, T_j) \in \mathrm{RF}(S)$ ($i \ne j$) and every other transaction $T_k \notin \{T_i, T_j\}$ that writes $x$:
  - if $T_i = T_0$, add the fixed arc $(T_j, T_k)$ (since $T_k$ cannot precede $T_0$);
  - if $T_j = T_\infty$, add the fixed arc $(T_k, T_i)$ (since $T_k$ cannot follow $T_\infty$);
  - otherwise add the bipole $(T_i, T_j, T_k) \in C$ (requiring $T_k$ to come either before $T_i$ or after $T_j$).

**Theorem (Papadimitriou, 1979).** A finite schedule $S$ of standard transactions is [view serializable](reads-from-final-writes-and-view-equivalence.md) if and only if its polygraph $P(S)$ is acyclic. (Testing polygraph acyclicity—and hence [view serializability](../../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/concurrency-protection-and-code-generation/view-serializability/view-serializability-np-complete.md)—is NP-complete.)

## Proof sketch

A total order $\pi$ on $\mathcal{T}$ (extended with $T_0$ first and $T_\infty$ last) defines a serial schedule $S_\pi$ with $\mathrm{RF}(S_\pi) = \mathrm{RF}(S)$ if and only if, for every $(T_i, x, T_j) \in \mathrm{RF}(S)$ ($i \ne j$), $T_i$ precedes $T_j$ in $\pi$ and no other writer $T_k$ of $x$ falls strictly between $T_i$ and $T_j$ in $\pi$ (i.e., either $T_k <_\pi T_i$ or $T_j <_\pi T_k$). A total order $\pi$ satisfies these constraints precisely when the directed graph of $\pi$ is compatible with $P(S)$; by topological sorting, such a total order exists iff $P(S)$ admits an acyclic compatible directed graph.

## Depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [VIEW SERIALIZABILITY is NP-complete](../../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/concurrency-protection-and-code-generation/view-serializability/view-serializability-np-complete.md)

## Proof depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)

## Sources

- C. H. Papadimitriou, "The Serializability of Concurrent Database Updates", *Journal of the ACM* 26(4):631–653, 1979, [doi:10.1145/322154.322158](https://doi.org/10.1145/322154.322158), Section 3, Theorem 1 and Lemma 2 (stated for histories without dead transactions, under the paper's final-state equivalence).
- G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, Section 3.7.2.
