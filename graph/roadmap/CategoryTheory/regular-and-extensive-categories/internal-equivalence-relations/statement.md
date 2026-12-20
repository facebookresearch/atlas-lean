# Internal equivalence relations

In a category, an internal equivalence relation on $X$ with relation object $R$ has projections $p,q:R\to X$ that are jointly monic: maps into $R$ agree if their composites with both $p$ and $q$ agree. It comes with a map $X\to R$ whose composites with both projections are the identity, and a map $R\to R$ interchanging the projections. It also has a chosen pullback of $q$ and $p$: writing its two projections as $a,b$ with $qa=pb$, there is a map $t$ from the pullback to $R$ satisfying $pt=pa$ and $qt=qb$.

Source: Mathlib, [`CategoryTheory.EquivalenceRelation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EquivalenceRelation.lean#L83 "CategoryTheory.EquivalenceRelation").
