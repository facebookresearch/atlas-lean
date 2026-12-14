# Least model equals least fixpoint for Datalog

Let $P$ be a [Datalog program](program.md), $I$ a finite set of [facts](fact.md) none of whose relations heads a rule of
$P$ (an instance over its extensional relations), and $T_P$ the [immediate consequence operator](t.md) of $P$. Then $T_P$
has a least fixpoint containing $I$, it equals the [minimum model](min-model.md) $P(I)$ of $P$ containing $I$, and

$$T_P^\omega(I) = P(I).$$

If moreover $P$ is [safe](safe-2.md) and $A$ is a list of values containing every entry of every fact of $I$ and every constant of $P$,
then $T_P^n(I) = P(I)$ for every $n$ at least the number of [possible intensional facts](possible-idb.md) over $A$: naive
iteration of $T_P$ from $I$ stabilizes after at most that many steps.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Theorems 12.3.2 and 12.3.4. <http://webdam.inria.fr/Alice/pdfs/all.pdf>
