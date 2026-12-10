# Groupoid

A groupoid is a category together with, for every morphism $f \colon X \to Y$, a morphism $f^{-1} \colon Y \to X$ such that $f^{-1} \circ f = 1_X$ and $f \circ f^{-1} = 1_Y$. Every morphism of a groupoid is therefore an isomorphism, and its inverse is the given one.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, Definition 1.1.12.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.Groupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid.lean#L40 "CategoryTheory.Groupoid").
