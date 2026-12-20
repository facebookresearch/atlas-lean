# Attack graph of a self-join-free conjunctive query

Fix a database schema with one primary key per relation name, as in
[Blocks and repairs under primary keys](blocks-and-repairs-under-primary-keys.md), with constants taken from the
infinite totally ordered set $\mathbf{dom}$ fixed there, and a set of variables disjoint from $\mathbf{dom}$. A
valuation of a set $U$ of variables is a map $U \to \mathbf{dom}$. The order $\le$ plays no role on this page; the
entailment below quantifies over valuations into $\mathbf{dom}$.

**Queries.** An atom $F = R(s_1, \dots, s_n)$ is a relation name $R$ of arity $n$ with primary key $\{1, \dots, k\}$,
applied to terms $s_1, \dots, s_n$, each a variable or a constant. Write $\mathrm{key}(F)$ for the set of variables
among $s_1, \dots, s_k$ and $\mathrm{vars}(F)$ for the set of variables among $s_1, \dots, s_n$. A Boolean conjunctive
query is a finite set $q = \{F_1, \dots, F_m\}$ of atoms, read as the sentence

$$
\exists u_1 \cdots \exists u_p \, (F_1 \wedge \cdots \wedge F_m), \qquad \{u_1, \dots, u_p\} = \mathrm{vars}(q),
$$

where $\mathrm{vars}(q)$ is the set of variables of its atoms; a database satisfies $q$ when some valuation of
$\mathrm{vars}(q)$ by constants maps every atom of $q$ to a fact of the database. The query $q$ is self-join-free if
no relation name occurs in two distinct atoms of $q$.

**Functional dependencies over the variables.** A functional dependency for $q$ is an expression $X \to Y$ with
$X, Y \subseteq \mathrm{vars}(q)$. A finite set $V$ of valuations of $\mathrm{vars}(q)$ satisfies $X \to Y$ if any two
valuations in $V$ that agree on every variable of $X$ agree on every variable of $Y$. A set $\Sigma$ of functional
dependencies for $q$ entails $X \to Y$, written $\Sigma \models X \to Y$, if every finite set of valuations that satisfies
each dependency of $\Sigma$ satisfies $X \to Y$: this is entailment of functional dependencies with the variables as
attributes and the valuations as tuples. For a set $p$ of atoms of $q$, let

$$
\mathcal K(p) = \{\mathrm{key}(F) \to \mathrm{vars}(F) : F \in p\}.
$$

**Attacks.** Let $q$ be a self-join-free Boolean conjunctive query. For an atom $F \in q$, let

$$
F^{+,q} = \{x \in \mathrm{vars}(q) : \mathcal K(q \setminus \{F\}) \models \mathrm{key}(F) \to x\}.
$$

The attack graph of $q$ is the directed graph whose vertices are the atoms of $q$, with an edge from $F$ to $G$, for
distinct atoms $F \ne G$ of $q$, exactly when there are atoms $F_0, F_1, \dots, F_\ell$ of $q$, not necessarily
distinct, with $F_0 = F$, $F_\ell = G$ and, for each $i \in \{1, \dots, \ell\}$, a variable

$$
x_i \in \big(\mathrm{vars}(F_{i-1}) \cap \mathrm{vars}(F_i)\big) \setminus F^{+,q}.
$$

All the variables $x_i$ avoid the same set $F^{+,q}$, the one of the starting atom $F$. Such an edge is an attack from
$F$ to $G$, written $F \rightsquigarrow G$. An attack $F \rightsquigarrow G$ is **weak** if
$\mathcal K(q) \models \mathrm{key}(F) \to \mathrm{key}(G)$, and **strong** otherwise. A directed cycle of the attack
graph is **strong** if at least one of its attacks is strong, and **weak** if all of its attacks are weak. The attack
graph is acyclic if it has no directed cycle.

## Depends on

- [Blocks and repairs under primary keys](blocks-and-repairs-under-primary-keys.md), for the schema with its primary
  keys.
- [Query](../../conjunctive-queries-and-join-processing/conjunctive-queries/query.md), for conjunctive queries whose terms are variables or constants; a Boolean
  query here is one with an empty head, written as the set of its body atoms.
- [Functional dependency](../../functional-dependencies/fd.md)
- [Entailment of functional dependencies](../../functional-dependencies/entails.md), with the variables of $q$ as the
  attributes.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the set of constants and valuations (p. 23:3), the paragraphs on atoms and key-equal facts and on Boolean conjunctive queries (p. 23:4), on functional dependencies and on the attack graph (p. 23:5), and the definitions of weak and strong attacks and strong cycles (p. 23:6); this page takes the case where no relation name is declared consistent, so that the source's set $\mathcal K(q^{\mathsf{cons}})$ is empty. <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3 (atoms and Boolean conjunctive queries, p. 3) and Section 4 (the sets $F^{+,q}$, attacks with witnesses, weak and strong attacks and cycles, p. 5). Background reference; the source is an unrefereed preprint. <https://arxiv.org/pdf/1501.07864v1>
