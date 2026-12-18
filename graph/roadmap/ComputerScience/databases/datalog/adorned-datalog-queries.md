# Adorned Datalog queries

Let $P$ be a Datalog program. Use a single query rule $q$ of the form

$$
Q(\bar u) \leftarrow R(\bar v),
$$

where $Q$ is fresh, $R$ is intensional in $P$, and the tuples contain variables and constants.
Every variable of $\bar u$ must occur in $\bar v$.

Require $P$ and $q$ to use a common fixed-arity signature: each relation name has one
arity, possibly zero, and every atom with that name has exactly that many arguments.
The input is a finite instance over the extensional schema of $P$: its facts use only
relation names occurring in rule bodies but not heads of $P$, with their prescribed arities.

An **adornment** $\gamma$ of a predicate has one letter per argument: $b$ for a bound position,
$f$ for a free one. Write $R^\gamma$ for the corresponding copy of $R$ and $\bar v|_\gamma$
for the subtuple in the $b$ positions, in argument order. The adorned query rule replaces $R$
by $R^\gamma$ with $b$ exactly at the constants of $\bar v$. All positions may be free or all bound.

For each rule of $P$ and each adornment of its head predicate, make a copy with that head
adornment. Choose an order of the body atoms for this copy, possibly different for different
head adornments. Initially mark the variables occurring at bound positions of the head.
At each body atom, assign $b$ to constants and to every occurrence of a marked variable, and
$f$ elsewhere. Only after assigning these letters mark all variables of this atom for the
rest of the scan. This is left-to-right sideways information passing. Use the resulting
adorned predicates for intensional atoms and keep extensional predicates unchanged.
The copies constitute the adorned program.

## Depends on

- [Datalog programs and the immediate consequence operator](datalog-programs-and-the-immediate-consequence-operator.md)
- [Schema](../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)
- [Rule](rule.md)
- [Is IDB](is-idb.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34, arities, instances and atoms), §12.1 (Definition 12.1.1 on p. 276 and the extensional schema on p. 277) and §13.2 (pp. 317–321, 324), especially the adornment procedure on p. 318.
