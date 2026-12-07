# An object perceiving a cocone as a colimit

Let $\mathcal E$ be a cartesian closed category, let $M$ be an object, and let
$c_j:X_j\to X$ be a cocone on a diagram $j\mapsto X_j$ indexed by a small category
$J$.

The object $M$ **perceives this cocone as a colimit** if the restriction morphisms
$M^{c_j}:M^X\to M^{X_j}$ make $M^X$ a limit of the contravariant diagram
$j\mapsto M^{X_j}$, indexed by $J^{\mathrm{op}}$.
If a limit of that diagram has been chosen, this says that the canonical comparison

$$
M^X\longrightarrow\lim_{j\in J^{\mathrm{op}}}M^{X_j}
$$

is an isomorphism. Equivalently, at every stage $S$, every compatible family of maps
$S\times X_j\to M$ extends uniquely to a map $S\times X\to M$.
The definition does not require the original cocone to be a colimit in
$\mathcal E$. An actual colimit cocone is always perceived in this sense.

## Depends on

- [Monoidal closed category](../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories-and-internal-homs/monoidal-closed-category.md)

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society
  Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, opening
  definition of a perceived colimit and the example (D.1).
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
