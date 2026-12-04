# The comma-colimit functor is a left Kan extension

For ordinary functors $L:\mathcal C\to\mathcal D$ and $F:\mathcal C\to\mathcal H$, suppose that every diagram on $L/X$ has the colimit required for the pointwise construction. The pointwise left Kan functor, with unit at $c$ given by the colimit leg indexed by $(c,1_{Lc})$, is an initial left extension of $F$ along $L$.

For every $G:\mathcal D\to\mathcal H$ and natural transformation $\eta:F\Rightarrow G\circ L$, the comparison at $X$ is induced by the cocone maps $G(a)\circ\eta_c$ for $(c,a:Lc\to X)$. These maps yield the unique natural transformation out of the extension compatible with its unit.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.pointwiseLeftKanExtensionIsUniversal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Pointwise.lean), the named construction and its proof.
