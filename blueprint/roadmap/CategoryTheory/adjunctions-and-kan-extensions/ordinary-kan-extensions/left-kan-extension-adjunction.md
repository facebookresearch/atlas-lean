# Left Kan extension is left adjoint to restriction

For ordinary categories $\mathcal C,\mathcal D,\mathcal H$ and a functor $L:\mathcal C\to\mathcal D$, assume that every $F:\mathcal C\to\mathcal H$ has a left Kan extension along $L$. The resulting left Kan extension functor is left adjoint to restriction:

$$
\operatorname{Lan}_L\dashv L^*:[\mathcal D,\mathcal H]\longrightarrow[\mathcal C,\mathcal H],\qquad L^*G=G\circ L.
$$


The adjunction is the natural bijection $\operatorname{Nat}(\operatorname{Lan}_L F,G)\cong\operatorname{Nat}(F,G\circ L)$ given by the left-extension units.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.lanAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean), the named declaration and its defining fields or comparison construction.
