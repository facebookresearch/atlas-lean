# Testing linear disjointness on one basis

Let $A$ lie between the fields $F$ and $E$ and let $F\to L\to E$ be a tower compatible with $F\to E$. Choose an $F$-basis $(a_i)_{i\in I}$ of $A$. If these elements of $E$ are linearly independent for scalars in $L$, then $A$ and $L$ are linearly disjoint over $F$ in $E$. The family need not span $E$ over $L$.

## Sources

- Z. Chatzidakis, [*Preliminaries on Fields*](https://www.math.ens.psl.eu/~zchatzid/papiers/3Fields.pdf), PDF of 1 July 2011, §1.2(3), p. 2, for the criterion formulated using a basis of the generated subring in the specified algebraically closed ambient field.
- R. Mennuni, [*Some basic results from field theory and algebraic geometry*](https://people.maths.ox.ac.uk/bays/mtpsf/mennuni.pdf), 14 April 2021, slide “Linear disjointness and freeness”, item 4 (PDF p. 36), applied with the subring equal to the extension field itself.
- Pinned Mathlib: [IntermediateField.LinearDisjoint.of_basis_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L250 "IntermediateField.LinearDisjoint.of_basis_left").
