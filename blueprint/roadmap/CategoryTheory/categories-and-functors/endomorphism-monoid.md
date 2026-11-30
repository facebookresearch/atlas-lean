# Endomorphism monoid of an object

For an object $X$ of a category, the endomorphisms of $X$ form a monoid $\operatorname{End}(X)$ whose product is composition in the order of function composition, $f \cdot g = f \circ g$ (first $g$, then $f$), and whose unit is $1_X$.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, Proposition 1.5.13 (the automorphism group $\mathsf{G}(g,g)$ of an object of a groupoid).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.End`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endomorphism.lean#L33 "CategoryTheory.End"), with its monoid structure [`CategoryTheory.End.monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endomorphism.lean#L69 "CategoryTheory.End.monoid").
