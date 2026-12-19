# Carmeli-Kroll: constant-delay enumeration of unions of conjunctive queries

Free-connexity extends from conjunctive queries to unions: a union of conjunctive queries whose members have free-connex union extensions, built from variables supplied by other members, can be enumerated with linear preprocessing and constant delay, even when members are intractable alone.

**Theorem (Carmeli and Kröll, 2021).** Let $\mathsf{DelayC_{lin}}$ be the class of queries whose answers can be enumerated, in the RAM model, with preprocessing linear in the database and constant delay. Let $Q = Q_1 \cup \dots \cup Q_n$ be a union of conjunctive queries with the same free variables. A *body-homomorphism* from $Q_j$ to $Q_i$ is a map $h : \mathrm{var}(Q_j) \to \mathrm{var}(Q_i)$ such that $R(h(\bar v))$ is an atom of $Q_i$ for every atom $R(\bar v)$ of $Q_j$ (no condition on free variables). A conjunctive query $Q_j$ *supplies* a set $V$ of variables if there is $S$ with $V \subseteq S \subseteq \mathrm{free}(Q_j)$ such that $Q_j$ is $S$-connex. An *extension sequence* for $Q$ is a sequence of unions $Q = Q^1, Q^2, \dots, Q^N$ where each $Q^{\ell}$ arises from $Q^{\ell - 1}$ by choosing a fresh relation symbol $R_\ell$ and a tuple $\bar v_\ell$ of variables supplied by some member $Q_p^{\ell'}$ with $\ell' < \ell$, and adding to each chosen member $Q_i^{\ell-1}$ the virtual atom $R_\ell(h(\bar v_\ell))$ for a body-homomorphism $h$ from $Q_p^1$ to $Q_i^1$ (other members are unchanged); $Q^N$ is a *union extension*. $Q_i$ is *union-free-connex* if it has a free-connex union extension, and $Q$ is *free-connex* if all its members are.

1. (Theorem 14) If $Q$ is free-connex, then $Q \in \mathsf{DelayC_{lin}}$.
2. There are free-connex unions in which some member is not free-connex: for $Q_1(x, y, w) \leftarrow R_1(x, z), R_2(z, y), R_3(y, w)$ and $Q_2(x, y, w) \leftarrow R_1(x, y), R_2(y, w)$, the member $Q_1$ is acyclic but not free-connex, $Q_2$ supplies $\{x, y, w\}$, the body-homomorphism $x \mapsto x, y \mapsto z, w \mapsto y$ yields the union extension $Q_1^{+}(x, y, w) \leftarrow R_1(x, z), R_2(z, y), R_3(y, w), R'(x, z, y)$, which is free-connex, so $Q_1 \cup Q_2 \in \mathsf{DelayC_{lin}}$.
3. (Theorem 34) Let $Q = Q_1 \cup Q_2$ be a union of two *difficult* conjunctive queries (self-join-free and not free-connex). If $Q$ is free-connex then $Q \in \mathsf{DelayC_{lin}}$; otherwise $Q \notin \mathsf{DelayC_{lin}}$, assuming the hypotheses mat-mul (two Boolean $n \times n$ matrices cannot be multiplied in time $O(n^2)$), hyperclique (for every $k \ge 3$, a $k$-hyperclique in a $(k-1)$-uniform hypergraph with $n$ vertices cannot be found in time $O(m)$, $m$ the number of hyperedges, as stated in the paper) and 4-clique (a 4-clique in a graph with $n$ vertices cannot be found in time $O(n^3)$, as stated in the paper).

## Expansion

The algorithm of item 1 has a provision phase and a final phase. In the provision phase, for each virtual atom, the supplying query $Q_p$ is run with the CDY algorithm on an $S$-connex tree, treating $S$ as free: this enumerates, with linear preprocessing and constant delay, a set $M$ of answers of $Q_p$ whose projection on the supplied variables equals that of all answers, and each enumerated element is a genuine answer to $Q$, output at once, so the cost of building the virtual relation is paid by outputs. The body-homomorphism guarantees that every answer of the full query $Q_i$ maps its image of the supplied variables into the virtual relation, so adding the virtual atom does not change the answers of $Q_i$. In the final phase each member is enumerated through its free-connex extension, and duplicates across members and with the provision phase are removed with constant overhead by the standard technique for unions of enumerable sets. The lower bounds in item 3 combine reductions from Boolean matrix multiplication, hyperclique and 4-clique detection to the enumeration of a non-free-connex member, using that the other member cannot supply the missing variables.

Key unstated prerequisites needed before this node is ready for formalization:

- Free-connex and $S$-connex acyclic conjunctive queries and their constant-delay enumeration by the CDY algorithm.
- Body-homomorphisms, supplied variable sets, extension sequences and union extensions.
- The fine-grained hypotheses mat-mul, hyperclique and 4-clique.

## Depends on

- [Free-connex acyclic conjunctive queries](free-connex-acyclic-conjunctive-queries.md)
- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Proof depends on

- [Free-connex acyclic conjunctive queries](free-connex-acyclic-conjunctive-queries.md)
- [Constant-delay enumeration of acyclic conjunctive queries is characterized by free-connexity](constant-delay-enumeration-of-acyclic-cqs-and-free-connexity.md)
- [Enumeration with linear preprocessing and constant delay](enumeration-with-linear-preprocessing-and-constant-delay.md)

## Sources

- N. Carmeli and M. Kröll, "On the enumeration complexity of unions of conjunctive queries", ACM Transactions on Database Systems 46(2) (2021), Article 5, [doi:10.1145/3450263](https://doi.org/10.1145/3450263) (free-connex unions of conjunctive queries, their tractability, and the classes for which free-connexity characterizes tractability, stated in the abstract).
