# The internal section functor

Let $\mathcal C$ be cartesian monoidal, let $B$ be a closed object, and choose
pullbacks along the curried identity $1\to B^B$. The section functor
$\Gamma_B:\mathcal C/B\to\mathcal C$ sends $p:E\to B$ to the pullback of
$E^B\xrightarrow{p^B}B^B$ along that identity. A map $E\to F$ over $B$
induces the corresponding pullback map. Evaluation identifies its parameter
families with sections $T\times B\to E$ over $B$.

## Sources

- Mathlib, `CategoryTheory.Over.sections`, `Mathlib.CategoryTheory.LocallyCartesianClosed.Sections`, lines 33–69 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LocallyCartesianClosed/Sections.lean#L67).
