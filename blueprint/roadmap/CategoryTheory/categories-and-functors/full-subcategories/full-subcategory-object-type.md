# Objects of an ordinary full subcategory

For an ordinary category $\mathcal C$ and a predicate $P$ on its objects, the native full-subcategory object type consists of a record $(X,h)$ with $X\in\mathcal C$ and $h:P(X)$. It is a subtype-like object wrapper. The category structure on these records is separately supplied by the induced-category instance.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/FullSubcategory.lean), CategoryTheory.ObjectProperty.FullSubcategory, lines 31–42.
