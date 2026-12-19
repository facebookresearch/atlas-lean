# Epimorphisms of condensed sets: statement

A map $f:X\to Y$ of condensed sets is an epimorphism if and only if, for every compact Hausdorff test space $S$ and section $y$ of $Y$ over $S$, there is a surjective continuous map $p:T\to S$ from another compact Hausdorff test space and a section $x$ of $X$ over $T$ with $f_T(x)=p^*y$. Here $f_T$ is the map on sections over $T$, and $p^*y$ is restriction of $y$ along $p$.

Source: Mathlib, [`CondensedSet.epi_iff_locallySurjective_on_compHaus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Epi.lean#L72 "CondensedSet.epi_iff_locallySurjective_on_compHaus").
