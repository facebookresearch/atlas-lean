# Equivalence of categories

An equivalence between categories $\mathsf{C}$ and $\mathsf{D}$ consists of functors $F \colon \mathsf{C} \to \mathsf{D}$ and $G \colon \mathsf{D} \to \mathsf{C}$, a natural isomorphism $\eta \colon 1_{\mathsf{C}} \cong G F$ and a natural isomorphism $\varepsilon \colon F G \cong 1_{\mathsf{D}}$, satisfying the triangle identity $\varepsilon_{F X} \circ F(\eta_X) = 1_{F X}$ for every object $X$ of $\mathsf{C}$ (so the data form an adjoint equivalence). Riehl and Leinster define an equivalence by the two natural isomorphisms alone; any such data can be promoted to an adjoint equivalence by replacing the unit or the counit, so the two notions make the same pairs of categories equivalent.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot, Definition 1.5.4 (without the triangle identity) and Corollary 4.3.6 (promotion to an adjoint equivalence).
- Tom Leinster, *Basic Category Theory*, Cambridge University Press, 2014, Definition 1.3.15 (without the triangle identity).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`CategoryTheory.Equivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L82 "CategoryTheory.Equivalence").
