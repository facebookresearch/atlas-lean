# Epimorphisms of light condensed sets: statement

A morphism $f:X\to Y$ of light condensed sets is an epimorphism exactly when each section $y$ of $Y$ on a light profinite space $S$ (a second-countable profinite space) admits a lift after a surjective map of light profinite spaces $p:T\to S$: there is $x$ in $X(T)$ satisfying $f_T(x)=p^*y$. Here $f_T$ acts on sections over $T$, and $p^*y$ denotes restriction along $p$.

Source: Mathlib, [`LightCondSet.epi_iff_locallySurjective_on_lightProfinite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Epi.lean#L53 "LightCondSet.epi_iff_locallySurjective_on_lightProfinite").
