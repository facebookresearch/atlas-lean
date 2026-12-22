# The Kleisli category of a monad

For a monad $T$ on a category $C$, write $\eta$ for its unit and $\mu$ for its multiplication. Then the Kleisli category has the objects of $C$ and arrows $X\to Y$ given by maps $X\to T Y$ in $C$. The identity is $\eta_X$; the composite of $f:X\to TY$ and $g:Y\to TZ$ is $\mu_Z\circ T(g)\circ f$.

## Idea

Ordinary composition cannot feed a $T Y$ into a map expecting a $Y$. Applying $T$ to the second arrow solves the type mismatch, and multiplication removes the extra layer of $T$.

## Statements

- [The Kleisli category of a monad](statement.md) (`CategoryTheory.Kleisli.category`)

## In Mathlib

- For type-valued monads, identity uses pure and composition uses bind: [`CategoryTheory.KleisliCat.categoryStruct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/KleisliCat.lean#L44 "CategoryTheory.KleisliCat.categoryStruct").
- For a lawful type monad $m:\mathrm{Type}_u\to\mathrm{Type}_u$, its type-level Kleisli category is equivalent to the Kleisli category of its categorical monad: [`CategoryTheory.kleisliCatEquivKleisli`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Types.lean#L47 "CategoryTheory.kleisliCatEquivKleisli").
