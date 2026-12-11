# Connected category

A category $\mathsf{J}$ is connected when it is nonempty and any two of its objects are joined by a finite zigzag of morphisms. The empty category is not connected under this convention. Mathlib states the condition as: $\mathsf{J}$ has at least one object and, for every set $\alpha$ in the universe of its objects, every functor $F$ from $\mathsf{J}$ to the discrete category on $\alpha$ is isomorphic to the constant functor at $F(j)$, for each object $j$.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, §3.4 (the definition of a connected category following Definition 3.4.7).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the functor-to-discrete formulation: [`CategoryTheory.IsConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/IsConnected.lean#L76 "CategoryTheory.IsConnected"), extending [`CategoryTheory.IsPreconnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/IsConnected.lean#L61 "CategoryTheory.IsPreconnected").
