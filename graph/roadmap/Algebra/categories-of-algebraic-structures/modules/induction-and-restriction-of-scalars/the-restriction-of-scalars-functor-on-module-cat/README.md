# The restriction-of-scalars functor on module categories

Let $f:R\to S$ be a unital ring homomorphism. On left modules whose carriers lie in one fixed universe, restriction of scalars is a functor from $S$-modules to $R$-modules. It keeps the additive group of an object and defines $r\cdot m=f(r)\cdot m$. On a morphism it retains the same additive map; that map is now viewed as $R$-linear.

## Idea

An $S$-linear map commutes with every scalar from $S$, in particular those of the form $f(r)$. That explains why maps need no new formula. There can be more maps after restriction: commuting just with the image of $R$ may be a weaker requirement.

Source: Mathlib, [`ModuleCat.restrictScalars`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/ChangeOfRings.lean#L85 "ModuleCat.restrictScalars").

## Statements

- [The restriction-of-scalars functor on module categories](statement.md)
- [A module over an algebra as a module over its base field](a-module-over-an-algebra-as-a-module-over-its-ba.md) — This is restriction along the algebra structure map in the case of a field of scalars.
- [Exactness survives restriction of scalars](exactness-survives-restriction-of-scalars.md) — This shows what the restriction functor does to the middle term of an exact complex.
- [Restriction of scalars as a contravariant pseudofunctor](restriction-of-scalars-as-a-contravariant-pseudo.md) — This organizes the functors for different ring maps and their compositions.
