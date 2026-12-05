# Categories enriched in a monoidal category

Let $V$ be an ordinary monoidal category and let $C$ be a type of objects. A $V$-enriched category on $C$ consists of an object $C(X,Y)$ of $V$ for every pair of objects, unit maps $\mathbf1\to C(X,X)$, and composition maps $C(X,Y)\otimes C(Y,Z)\to C(X,Z)$. The unit maps and composition satisfy the two unit diagrams, using the left and right unitors, and the associative composition diagram, using the monoidal associator. An ordinary category structure on $C$ is not an input to this datum.

## Construction

Record the hom objects, units, compositions and the three compatibility equations. With $V$ the cartesian monoidal category of topological spaces, the same datum consists of hom spaces, identity points and jointly continuous composition maps. This describes ordinary space enrichment.

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean), EnrichedCategory, the monoidal-category parameters at line 52 and all class fields at lines 59–69: all hom, unit, composition and associator/unitor fields.
- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCat/Monoidal.lean), cartesian monoidal TopCat, lines 27–29.
