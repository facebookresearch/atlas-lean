# Enriched functors

Let $V$ be a monoidal category and let $C,D$ be $V$-enriched categories. A $V$-enriched functor $F:C\to D$ consists of a function on objects and, for every $X,Y\in C$, a morphism

$$
F_{X,Y}:C(X,Y)\longrightarrow D(FX,FY)
$$

in $V$. It preserves the identity morphisms $I_V\to C(X,X)$ and the composition morphisms $C(X,Y)\otimes C(Y,Z)\to C(X,Z)$: composing an identity with $F_{X,X}$ gives the identity of $FX$, and the two maps from $C(X,Y)\otimes C(Y,Z)$ to $D(FX,FZ)$, obtained by composing first or applying the two $F$-maps first, agree.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), CategoryTheory.EnrichedFunctor, lines 293–303.
