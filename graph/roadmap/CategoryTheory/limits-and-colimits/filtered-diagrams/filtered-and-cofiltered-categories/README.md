# Filtered and cofiltered categories

A category $C$ is filtered if it has an object, every two objects have arrows to a common object, and for any parallel arrows $f,g:X\to Y$ there is an arrow $h:Y\to Z$ with $h\circ f=h\circ g$.

## Idea

In a directed poset two stages have a common upper bound. A category can also have several arrows between the same stages: filteredness asks that two such choices agree after passing to a later stage. Cofilteredness reverses the arrows.

## Statements

- [The filtered category condition](the-filtered-category-condition.md) — `CategoryTheory.IsFiltered`.
- [The cofiltered category condition](the-cofiltered-category-condition.md) — `CategoryTheory.IsCofiltered`. The dual condition serves inverse diagrams: it compares stages by arrows from a common earlier stage.

## In Mathlib

- [Connectedness of a filtered category — `CategoryTheory.IsFiltered.isConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Connected.lean#L37 "CategoryTheory.IsFiltered.isConnected")
- [Filteredness detected with comma categories — `CategoryTheory.isFiltered_of_isFiltered_costructuredArrow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/CostructuredArrow.lean#L61 "CategoryTheory.isFiltered_of_isFiltered_costructuredArrow")
- [A criterion using representable coflatness — `CategoryTheory.isFiltered_of_representablyCoflat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Flat.lean#L34 "CategoryTheory.isFiltered_of_representablyCoflat")
- [Filteredness of the Grothendieck construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Grothendieck.lean#L49 "CategoryTheory.instIsFilteredGrothendieckOfαCategoryObjCat")
- [A size bound for filtered closure — `CategoryTheory.IsFiltered.small_fullSubcategory_filteredClosure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Small.lean#L102 "CategoryTheory.IsFiltered.small_fullSubcategory_filteredClosure")
- [A limit criterion for filteredness — `CategoryTheory.IsFiltered.iff_nonempty_limit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Filtered.lean#L41 "CategoryTheory.IsFiltered.iff_nonempty_limit")
