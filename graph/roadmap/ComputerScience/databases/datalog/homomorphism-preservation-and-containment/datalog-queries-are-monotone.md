# Datalog queries are monotone

Every Datalog query $(P, R)$, for a [Datalog program](../program.md) $P$ and a relation name $R$, is monotone: for all sets of [facts](../fact.md) $D \subseteq D'$, every answer of $(P, R)$ on $D$ is an answer on $D'$.

## Remarks

The sources state the result for databases $D \subseteq D'$ over a schema $\mathbf S$, a special case.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Corollary 36.7 (p. 334).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Exercise 12.10.
- The form for arbitrary sets of facts is derived here.
