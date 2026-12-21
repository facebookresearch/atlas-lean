# Linear disjointness in a common field

Let $A$ be an intermediate field of $E/F$, and let $F\to L\to E$ be field embeddings whose composite gives the specified embedding $F\to E$. Write $j:L\to E$ for the second embedding. The fields $A$ and $L$ are *linearly disjoint over $F$ in $E$* when multiplication of $A$ and $j(L)$ induces an injective map

$$
A\otimes_F j(L)\longrightarrow E,\qquad a\otimes b\longmapsto ab.
$$

This tests the images in the given common field; no algebraicity assumption is imposed.

## Sources

- The Stacks Project, *Fields*, [Definition 9.27.2, with multiplication taking values in the compositum (Tag 09IF)](https://stacks.math.columbia.edu/tag/09IF), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- Z. Chatzidakis, [*Preliminaries on Fields*](https://www.math.ens.psl.eu/~zchatzid/papiers/3Fields.pdf), PDF of 1 July 2011, §1.2(1)–(2), p. 2, for the equivalent multiplication map to the generated subring in an algebraically closed ambient field.
- Pinned Mathlib: [IntermediateField.LinearDisjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L156 "IntermediateField.LinearDisjoint").
