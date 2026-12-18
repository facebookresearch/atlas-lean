# Blocks and repairs under primary keys

Fix a database schema: a finite set of relation names, where each relation name $R$ has an arity $n \ge 1$ and a
primary key $\{1, \dots, k\}$ with $1 \le k \le n$, its first $k$ positions. A fact $R(a_1, \dots, a_n)$ is a
relation name $R$ of arity $n$ applied to $n$ constants, and a database $db$ is a finite set of facts whose relation
names belong to the schema. A database may violate its primary keys.

- Two facts are **key-equal** if they have the same relation name $R$ and agree on the first $k$ positions, where
  $\{1, \dots, k\}$ is the primary key of $R$.
- A **block** of $db$ is a maximal set of pairwise key-equal facts of $db$; an $R$-block is a block of facts with
  relation name $R$.
- A set of facts is **consistent** if no two distinct facts in it are key-equal.
- A **repair** of $db$ is a consistent subset $r \subseteq db$ that is maximal under inclusion: no consistent subset of
  $db$ strictly contains $r$. The set of repairs of $db$ is written $\mathrm{rset}(db)$.

## Related topics

- [Repairs are block selections](repairs-are-block-selections.md)

## Depends on

- [Schema](../conjunctive-queries/schema.md), for a finite set of relation names with arities; this page adds a
  primary key to each relation name.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the paragraphs on atoms and key-equal facts and on databases, blocks and repairs, p. 23:4. <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 5.1 (key dependencies, primary keys, key-equal facts and blocks), pp. 11–12. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>
