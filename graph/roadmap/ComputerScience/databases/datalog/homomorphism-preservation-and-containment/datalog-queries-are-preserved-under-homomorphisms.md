# Datalog queries are preserved under homomorphisms

Let $P$ be a [Datalog program](../program.md), $R$ a relation name and $C$ the set of constants of $P$. For sets of [facts](../fact.md) $D, D'$ and a map $h$ of the domain that is the identity on $C$ and sends every fact of $D$ to a fact of $D'$, $h$ sends every answer of the Datalog query $(P, R)$ on $D$ to an answer on $D'$. The condition on $C$ cannot be dropped: for some program $P$, relation name $R$, sets of facts $D, D'$ and map $h$ sending every fact of $D$ to a fact of $D'$, some answer $\bar a$ of $(P, R)$ on $D$ has $h(\bar a)$ not an answer on $D'$.

## Remarks

The sources state the result for databases $D, D'$ over a schema $\mathbf S$, maps $h : \mathrm{Dom}(D) \to \mathrm{Dom}(D')$ that are the identity on $C \cap \mathrm{Dom}(D)$, and answers $\bar a \in \mathrm{Dom}(D)^k$. Such a map extends to a map of the whole domain that is the identity on $C$, so that form is a special case. For constant-free programs the condition on $C$ is vacuous.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 36.1 and Corollary 36.6 (pp. 329–334).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Lemma 12.5.1 (p. 301), for constant-free programs, and Exercise 12.21.
- The form for arbitrary sets of facts and maps of the whole domain is derived here.
