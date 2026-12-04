# A category enriched in compactly generated spaces

A compactly generated topological category $\mathcal C$ has a specified set of objects, spaces $\mathcal C(x,y)\in\mathsf{CG}_u$, identity points $1_x\in\mathcal C(x,x)$ and continuous composition maps

$$
\mathcal C(x,y)\times_k\mathcal C(y,z)\longrightarrow\mathcal C(x,z).
$$

They obey the two identity laws and associativity. These are the existing generic $\mathrm{EnrichedCategory}$ data specialized to the constructed Cartesian monoidal category $\mathsf{CG}_u$. Its underlying ordinary arrows are the points of the mapping spaces. If an ordinary category with separately specified morphism types is supplied, identification of those morphisms with the mapping-space points is additional compatibility data.

## Depends on

- [Enriched category](../enriched-category.md)
- [Compactly generated category](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-category.md)
- [Compactly generated cartesian monoidal category](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-cartesian-monoidal-category.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), VII Section 2, Definition 2.2 and surrounding enrichment convention, pp. 130–132.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean), CategoryTheory.EnrichedOrdinaryCategory; lines 31–44, for the distinct compatibility datum.
