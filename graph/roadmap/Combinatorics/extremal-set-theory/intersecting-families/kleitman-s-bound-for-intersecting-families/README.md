# Kleitman's bound for intersecting families

Let $E$ be a nonempty finite type with decidable equality and $n$ elements. For $m$ indexed families of subsets of $E$, suppose every pair of members of any one family intersects, including a member paired with itself. Their union has at most $2^n-2^{n-m}$ distinct members; subtraction in the exponent is truncated at zero.

## Idea

For one family the bound is half of the power set. Pairing each set with its complement explains that special case, since a family cannot contain both.

## Statements

- [A bound on the union of intersecting families](a-bound-on-the-union-of-intersecting-families.md) (`Finset.card_biUnion_le_of_intersecting`)
