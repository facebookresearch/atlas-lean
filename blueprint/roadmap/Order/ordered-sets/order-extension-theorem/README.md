# Order extension theorem

Every partial order on a set extends to a linear order on the same set: one can always add comparisons between incomparable elements, without breaking reflexivity, transitivity or antisymmetry, until any two elements are comparable.

## Idea

The partial orders extending a given one, ordered by inclusion, form a family in which every chain has an upper bound (its union), so Zorn's lemma gives a maximal extension. A maximal partial order is total: if $x$ and $y$ were incomparable, declaring everything below $x$ to lie below everything above $y$ would give a strictly larger partial order. For a finite set the same conclusion is the existence of a topological ordering, with no appeal to choice.

## Statements

- [Szpilrajn extension theorem](szpilrajn-extension-theorem.md)

## Sources

- E. Szpilrajn, "Sur l'extension de l'ordre partiel", *Fundamenta Mathematicae* 16 (1930), 386–389, <https://doi.org/10.4064/fm-16-1-386-389>.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `extend_partialOrder` in `Mathlib/Order/Extension/Linear.lean` (proof by Zorn's lemma, lines 30–76).
