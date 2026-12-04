# Pointwise left Kan extensions are comma-category colimits

Let $L:\mathcal C\to\mathcal D$ and $F:\mathcal C\to\mathcal H$ be functors of ordinary categories. Assume that $F$ has both a chosen left Kan extension along $L$ and a pointwise left Kan extension: for every $X\in\mathcal D$, the diagram on the comma category $L/X$ taking $(c,Lc\to X)$ to $F(c)$ has a colimit. There is a canonical isomorphism

$$
(\operatorname{Lan}_L F)(X)\ \cong\ \operatorname*{colim}_{(c,Lc\to X)\in L/X}F(c).
$$


Here the chosen universal extension agrees with the pointwise construction by uniqueness of left Kan extensions. The assumption concerns the selected $F$, rather than all functors into $\mathcal H$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.leftKanExtensionObjIsoColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean), the named declaration and its defining fields or comparison construction.
