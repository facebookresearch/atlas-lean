# Cyclicity for a splitting field of a Kummer binomial

Let $K$ be a field, $n$ a positive integer and $a\in K$. Suppose there is a primitive $n$th root of unity in $K$ and $X^n-a$ is irreducible in $K[X]$. If $L/K$ is a splitting field for this binomial, the group of $K$-algebra automorphisms of $L$ is cyclic. There is no characteristic-zero hypothesis.

## Idea

For $n=1$ the binomial is linear and the automorphism group is trivial. For $n>1$, irreducibility forces $a\ne0$. Choose a root $\alpha$. Each automorphism sends $\alpha$ to $\zeta\alpha$ for an $n$-th root of unity $\zeta$ in $K$. Since the automorphisms fix $K$, [$\sigma\mapsto\sigma(\alpha)/\alpha$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/KummerExtension.lean#L417 "autEquivRootsOfUnity") is a homomorphism; since $L=K(\alpha)$, it is injective. Its image is a finite subgroup of $K^\times$, hence cyclic. The [version for nonzero $a$ without irreducibility](../kummer-extension-is-cyclic.md) gives an order dividing $n$.

## Statements

- [Cyclic automorphisms of a binomial splitting field](cyclic-automorphisms-of-a-binomial-splitting-fie.md) — `isCyclic_of_isSplittingField_X_pow_sub_C`.
