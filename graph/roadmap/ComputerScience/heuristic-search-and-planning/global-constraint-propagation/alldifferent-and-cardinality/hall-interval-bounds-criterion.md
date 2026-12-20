# The Hall-interval criterion for bounds consistency

Let $X_1,\ldots,X_n$ be distinct variables with nonempty finite integer domains $D_1,\ldots,D_n$, subject to ALLDIFFERENT. For each nonempty finite integer interval $I$, let $H(I)=\{i:D_i\subseteq I\}$. The constraint is bounds consistent if and only if both conditions hold:

1. For every such $I$, $|H(I)|\le |I|$.
2. Whenever $|H(I)|=|I|$, every $j\notin H(I)$ satisfies $\{\min D_j,\max D_j\}\cap I=\varnothing$.

The second test is on endpoints, not on all the values of $D_j$. Bounds consistency asks for a pairwise distinct tuple supporting each endpoint, with the other variables taking values in their integer hulls.

## Depends on

- [The ALLDIFFERENT constraint](alldifferent-constraint.md): requires pairwise distinct values.
- [Hall intervals](hall-interval.md): the contained-domain count and its equality case.
- [Bounds and range consistency](../bounds-and-range-consistency.md): the endpoint support condition being characterized.

## Proof depends on

- [Hall-interval exclusion](hall-interval-exclusion.md): the outside variables cannot take a value in a saturated interval.
- [Hall's marriage theorem for a finite family of finite sets](halls-marriage-theorem-for-finite-families.md): Puget uses the distinct-representatives criterion for the variable domains.

## Sources

- J.-F. Puget, [“A Fast Algorithm for the Bound Consistency of Alldiff Constraints”](https://cdn.aaai.org/AAAI/1998/AAAI98-051.pdf), AAAI 1998, §2, the corollary to Hall's theorem and Proposition 3, pp. 360–361.
- W. J. van Hoeve, [“The alldifferent Constraint: A Survey”](https://arxiv.org/abs/cs/0105015v1), §4, Definition 7 and Proposition 4 (Puget).
- [Hall's marriage theorem for finite families in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean#L242 "Finset.all_card_le_biUnion_card_iff_existsInjective'") is the distinct-representatives theorem used in the proof, not the bounds-consistency criterion itself.
