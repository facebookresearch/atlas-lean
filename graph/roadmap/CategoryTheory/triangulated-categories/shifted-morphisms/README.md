# Shifted morphisms

Let $C$ be a category with shift functors $S_m$ indexed by an additive monoid $M$. For objects $X,Y$ of $C$ and $m\in M$, the type of degree-$m$ shifted morphisms from $X$ to $Y$ is $\operatorname{Hom}_C(X,S_m(Y))$.

## Idea

Degree is encoded in the target rather than in a new kind of arrow. A degree-zero shift is isomorphic to the identity, connecting this notation to ordinary hom sets.

## Statements

- [Morphisms into a shifted target](morphisms-into-a-shifted-target.md) — `CategoryTheory.ShiftedHom`.

## In Mathlib

- [Shifted morphisms and opposite categories](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Shift/ShiftedHomOpposite.lean#L35 "CategoryTheory.ShiftedHom.opEquiv")
