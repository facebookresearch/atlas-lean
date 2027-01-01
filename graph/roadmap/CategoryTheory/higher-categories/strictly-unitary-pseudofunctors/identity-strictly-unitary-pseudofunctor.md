# The identity strictly unitary pseudofunctor

For a bicategory $B$, the identity strictly unitary pseudofunctor
$\mathrm{Id}_B:B\to B$ fixes every object, one-cell and two-cell.
Its functor on each hom-category is the identity functor.

Write $1_x$ for the identity one-cell at $x$ and $f;g$ for the composite
of $f:x\to y$ followed by $g:y\to z$. The unit comparison
$\mathrm{Id}_B(1_x)\cong 1_{\mathrm{Id}_B(x)}$ is the identity
isomorphism of $1_x$. The compositor
$\mathrm{Id}_B(f;g)\cong \mathrm{Id}_B(f);\mathrm{Id}_B(g)$ is the
identity isomorphism of $f;g$.

## Sources

- Mathlib, [`CategoryTheory.StrictlyUnitaryPseudofunctor.id`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/StrictlyUnitary.lean#L342-L348).
