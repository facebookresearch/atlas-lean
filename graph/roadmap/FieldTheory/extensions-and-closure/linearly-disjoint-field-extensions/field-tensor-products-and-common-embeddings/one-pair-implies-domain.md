# One linearly disjoint pair of embeddings makes the tensor product a domain

Let $A$ and $B$ be field extensions of $F$. Suppose there is a field $K/F$ and there are $F$-embeddings $i:A\to K$ and $j:B\to K$ whose images are linearly disjoint over $F$. Then $A\otimes_F B$ is an integral domain.

The disjointness assumption is on those particular images in $K$: the multiplication map $i(A)\otimes_F j(B)\to K$ is injective. Neither extension is assumed algebraic.

## Sources

- Zoé Chatzidakis, [*Preliminaries on Fields*](https://www.math.ens.psl.eu/~zchatzid/papiers/3Fields.pdf), PDF of 1 July 2011, §1.2(1)–(2), p. 2, for the multiplication-map characterization of linear disjointness inside a fixed algebraically closed overfield. The domain conclusion for the abstract tensor product from any such pair of embeddings is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.isDomain'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L622 "IntermediateField.LinearDisjoint.isDomain'").
