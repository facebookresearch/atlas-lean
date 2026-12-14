# Non-monotone queries are not expressible in Datalog

Let $Q$ be a query sending each set of [facts](../fact.md) to a set of tuples. If $Q$ is not monotone, that is,
$D \subseteq D'$ and $Q(D) \not\subseteq Q(D')$ for some sets of facts $D, D'$, then no Datalog query expresses $Q$: there
are no [Datalog program](../program.md) $P$ and relation name $R$ with $Q(D) = \{\bar t : R(\bar t) \in P(D)\}$ for every
set of facts $D$, where $P(D)$ is the [minimum model](../min-model.md) of $P$ containing $D$. For example, for every
relation name $E$, the Boolean query asking whether the graph whose edges are the pairs $(x, y)$ with $E(x, y)$ is
2-colorable is not expressible in Datalog: adding edges can destroy 2-colorability.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Corollary 36.7 and Exercise 4.24.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Exercises 12.10 and 12.12.
