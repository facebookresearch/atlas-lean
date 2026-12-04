# Constructing the pointwise left Kan functor

For ordinary categories and functors $L:\mathcal C\to\mathcal D$, $F:\mathcal C\to\mathcal H$, assume that each comma diagram on $L/X$ taking $(c,Lc\to X)$ to $F(c)$ has a colimit. Define a functor on $\mathcal D$ by

$$
X\longmapsto\operatorname*{colim}_{(c,Lc\to X)\in L/X}F(c).
$$

A morphism $u:X\to Y$ acts through the functor $L/X\to L/Y$ that postcomposes the structure arrow with $u$. The colimit universal property gives its map, and the identity and composition laws follow on the colimit legs.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Functor.pointwiseLeftKanExtension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Pointwise.lean), the named construction and its proof.
