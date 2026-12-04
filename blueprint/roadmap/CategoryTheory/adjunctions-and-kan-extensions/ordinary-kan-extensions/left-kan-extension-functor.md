# The ordinary left Kan extension functor

Let $L:\mathcal C\to\mathcal D$ be a functor of ordinary categories and let $\mathcal H$ be an ordinary category. Suppose that every $F:\mathcal C\to\mathcal H$ has a left Kan extension along $L$. Choosing these extensions defines a functor

$$
\operatorname{Lan}_L:[\mathcal C,\mathcal H]\longrightarrow[\mathcal D,\mathcal H].
$$


For a natural transformation $\varphi:F\Rightarrow G$, its image is the unique transformation between the chosen extensions whose restriction along $L$ composes with the extension unit of $F$ to give the extension unit of $G$ after $\varphi$. The existence assumption quantifies over all $F$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.lan](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean), the named declaration and its defining fields or comparison construction.
