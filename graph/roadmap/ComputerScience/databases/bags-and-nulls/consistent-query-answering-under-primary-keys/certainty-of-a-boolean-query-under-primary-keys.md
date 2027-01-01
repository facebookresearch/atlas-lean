# Certainty of a Boolean query under primary keys

Fix a database schema with one primary key per relation name, with facts, databases and repairs as in
[Blocks and repairs under primary keys](blocks-and-repairs-under-primary-keys.md). A Boolean query $q$ assigns true
or false to every database over the schema and is closed under isomorphism; write $db \models q$, and say that $db$
satisfies $q$, when $q$ assigns true to $db$.

For a Boolean query $q$, $\mathrm{CERTAINTY}(q)$ is the decision problem whose input is a database $db$, which may
violate its primary keys, and which asks whether every repair $r$ of $db$ satisfies $q$:

$$
db \in \mathrm{CERTAINTY}(q) \iff r \models q \text{ for every } r \in \mathrm{rset}(db).
$$

The query $q$ is fixed and is not part of the input, so each Boolean query $q$ gives its own problem, and its
complexity is measured in the size of $db$ alone (data complexity).

## Depends on

- [Blocks and repairs under primary keys](blocks-and-repairs-under-primary-keys.md)

## Proof depends on

None.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 1, p. 23:1 (CERTAINTY(q) for every Boolean query $q$), and Section 3, the paragraph on Boolean conjunctive queries (Boolean queries, closed under isomorphism, p. 23:4) and the paragraph on consistent query answering (p. 23:5). <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 4 (the problem CERTAINTY(q, Σ) with the query and the constraints fixed, data complexity), p. 10. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>
