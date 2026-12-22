# Internal equivalence relations

In a category, an internal equivalence relation on $X$ with relation object $R$ has projections $p,q:R\to X$ that are jointly monic: maps into $R$ agree if their composites with both $p$ and $q$ agree. It comes with a map $X\to R$ whose composites with both projections are the identity, and a map $R\to R$ interchanging the projections. It also has a chosen pullback of $q$ and $p$: writing its two projections as $a,b$ with $qa=pb$, there is a map $t$ from the pullback to $R$ satisfying $pt=pa$ and $qt=qb$.

## Idea

In sets the pullback consists of composable pairs $(x,y),(y,z)$. The transitivity map assigns the pair $(x,z)$; joint monicity means that the endpoints determine the pair.

## Statements

- [Internal equivalence relations](statement.md) — `CategoryTheory.EquivalenceRelation`.
