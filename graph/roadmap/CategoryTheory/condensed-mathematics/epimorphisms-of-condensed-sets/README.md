# Epimorphisms of condensed sets

A map $f:X\to Y$ of condensed sets is an epimorphism if and only if, for every compact Hausdorff test space $S$ and section $y$ of $Y$ over $S$, there is a surjective continuous map $p:T\to S$ from another compact Hausdorff test space and a section $x$ of $X$ over $T$ with $f_T(x)=p^*y$. Here $f_T$ is the map on sections over $T$, and $p^*y$ is restriction of $y$ along $p$.

## Idea

For a cover by two pieces one may get a lift on each piece but no agreement on their overlap. Such local lifts can witness epimorphy without providing a sectionwise right inverse.

## Statements

- [Epimorphisms of condensed sets: statement](statement.md) (`CondensedSet.epi_iff_locallySurjective_on_compHaus`)

## In Mathlib

- [The functor from compact Hausdorff spaces to condensed sets preserves epimorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/EffectiveEpi.lean#L24 "instPreservesEpimorphismsCompHausCondensedSetCompHausToCondensed")
