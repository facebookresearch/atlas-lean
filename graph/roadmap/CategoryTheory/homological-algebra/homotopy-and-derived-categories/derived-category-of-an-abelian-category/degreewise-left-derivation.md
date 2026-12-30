# The degreewise left derived functor

Let $F:\mathcal A\to\mathcal B$ be [additive](../../../additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md) between abelian categories.
Assume every object of $\mathcal A$ admits a projective resolution, and fix $n\in\mathbb N$,
including the possibility $n=0$. The left derived functor $L_nF:\mathcal A\to\mathcal B$
is the composite that first takes projective resolutions in the homotopy category of
nonnegatively indexed chain complexes, then applies $F$ term by term in that category,
then takes homology in degree $n$.

Here a projective resolution of $A$ is a chain complex of projective objects in degrees
$0,1,\ldots$ with a quasi-isomorphism to the complex concentrated at $A$ in degree zero.

## Sources

- The mathlib Community, *mathlib4*, [`CategoryTheory.Functor.leftDerived`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/LeftDerived.lean#L104 "CategoryTheory.Functor.leftDerived") at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Same revision, [`CategoryTheory.Functor.leftDerivedToHomotopyCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/LeftDerived.lean#L63) and [`CategoryTheory.ProjectiveResolution`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Projective/Resolution.lean#L40).
