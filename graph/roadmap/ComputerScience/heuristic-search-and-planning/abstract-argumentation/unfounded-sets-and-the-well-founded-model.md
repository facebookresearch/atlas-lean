# Unfounded sets and the well-founded model of a logic program

The well-founded semantics assigns a three-valued partial interpretation to a normal logic program by deriving atoms whose rules succeed and negating the greatest set of atoms that no rule can support.

Let $P$ be a finite first-order normal logic program, and let $G_P$ be the set of all ground instances of clauses of $P$ over its Herbrand universe. A *partial interpretation* $I$ is a consistent set of ground literals. Write $\ell^*$ for the complementary literal of $\ell$. A ground-clause body is *true in* $I$ when every literal in the body belongs to $I$, and it is *false in* $I$ when $\ell^*\in I$ for some body literal $\ell$.

A set $S$ of ground atoms is *unfounded with respect to* $I$ if, for every clause $C\in G_P$ whose head lies in $S$, either the body of $C$ is false in $I$, or the body contains a positive atom belonging to $S$. Let $\mathrm{GUS}_P(I)$ be the greatest unfounded set with respect to $I$, and put

$$
T_P(I)=\{b:\text{some }C\in G_P\text{ has head }b\text{ and body true in }I\}.
$$

The *well-founded operator* is

$$
W_P(I)=T_P(I)\cup\neg\mathrm{GUS}_P(I),
$$

where $\neg S=\{\neg a:a\in S\}$. The operator $W_P$ is monotone when sets of ground literals are ordered by inclusion. Starting with $W_P^0(\emptyset)=\emptyset$, define successor stages by $W_P^{\alpha+1}(\emptyset)=W_P(W_P^\alpha(\emptyset))$ and limit stages by unions. These iterates form an increasing chain of consistent partial interpretations, stabilize at the least fixed point of $W_P$, and that fixed point is the *well-founded model* of $P$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, pp. 343–344: $G_P$, complementary literals, partial interpretations, unfounded sets, $T_P$, the greatest unfounded set, the monotone operator $W_P$, and the well-founded model immediately before Theorem 50.
