# Cyclicity for a splitting field of a Kummer binomial

Let $K$ be a field, $n$ a positive integer and $a\in K$. Suppose there is a primitive $n$th root of unity in $K$ and $X^n-a$ is irreducible in $K[X]$. If $L/K$ is a splitting field for this binomial, the group of $K$-algebra automorphisms of $L$ is cyclic. There is no characteristic-zero hypothesis.

## Idea

Follow the image of a chosen root of the binomial. The possible changes are multiplications by roots of unity rather than arbitrary permutations of the roots. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/KummerExtension.lean#L470 "isCyclic_of_isSplittingField_X_pow_sub_C").

## Statements

- [Cyclic automorphisms of a binomial splitting field](cyclic-automorphisms-of-a-binomial-splitting-fie.md) — `isCyclic_of_isSplittingField_X_pow_sub_C`.
