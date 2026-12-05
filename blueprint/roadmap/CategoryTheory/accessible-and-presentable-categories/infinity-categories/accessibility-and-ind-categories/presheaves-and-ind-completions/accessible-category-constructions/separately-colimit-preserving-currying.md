# Currying separately colimit-preserving functors

For U-presentable C,D,E, currying gives an equivalence between bifunctors C×D→E preserving U-small colimits separately and U-colimit-preserving functors C→Fun^L_U(D,E).

## Proof sketch

Ordinary infinity-categorical currying is an equivalence of full functor categories. Preservation in the D-variable selects Fun^L(D,E); since its U-small colimits are pointwise, preservation in the C-variable selects precisely Fun^L(C,Fun^L(D,E)). Restriction and uncurrying preserve those pointwise colimits.

## Depends on

- [Presentability of colimit-preserving functors](colimit-preserving-functor-category.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Remark 5.5.3.9 and Proposition 5.5.3.8.
