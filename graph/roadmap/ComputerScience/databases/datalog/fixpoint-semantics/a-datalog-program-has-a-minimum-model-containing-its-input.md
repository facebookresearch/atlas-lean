# A Datalog program has a minimum model containing its input

Let $P$ be a [safe](../safe-2.md) [Datalog program](../program.md), $I$ a finite set of [facts](../fact.md), $A$ a list of values
containing every entry of every fact of $I$ and every constant of $P$, and $B(P, I)$ the set of the facts of $I$ and the
[possible intensional facts](../possible-idb.md) over $A$; when $A$ lists $\mathrm{adom}(P, I)$, the constants of $P$ and $I$,
$B(P, I)$ agrees with $I$ on the extensional relations and contains every intensional fact over $\mathrm{adom}(P, I)$. Then
$B(P, I)$ is a [model](../is-model.md) of $P$ containing $I$, and if $X$ is the set of all models of $P$ that contain
$I$, then

1. $\bigcap X$ is the [minimum model](../min-model.md) of $P$ containing $I$, written $P(I)$;
2. every entry of every fact of $P(I)$ is in $A$, so $\mathrm{adom}(P(I)) \subseteq \mathrm{adom}(P, I)$ when $A$ lists
   $\mathrm{adom}(P, I)$; and
3. $P(I)$ agrees with $I$ on every relation that heads no rule of $P$, in particular on every extensional relation.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definition 12.2.1, Lemma 12.2.2 and Theorem 12.2.3 (pp. 279–281).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 35.5, Proposition 35.6 and Theorem 35.8 (pp. 322–324).
- The form for an arbitrary finite set of facts $I$ and a list $A$ of values is derived here.
