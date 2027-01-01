# An order bound from a nilpotent basis difference

Let $A$ be a nonzero commutative ring with identity, $G$ an abelian group and $g\in G$. In the group algebra $A[G]$ write $[g]$ for the basis element indexed by $g$, with $[g][h]=[gh]$ and $[1_G]=1$. For every integer $m\ge1$,

$$
([g]-1)^m=0\quad\Longrightarrow\quad g^d=1_G\text{ for some integer }1\le d\le m.
$$

In particular, if $A[G]$ is unit-additive, every element of $G$ has finite order. The exponent $m$ may depend on $g$.

## Depends on

- [Unit-additive rings](unit-additive.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md), for the independent group symbols.
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Augmentation ideal of a group algebra](../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/group-algebra-augmentation-ideal.md), for the quotient map that sends every group-basis symbol to one.
- A unital ring homomorphism sends units to units, and zero is not a unit in a nonzero ring.
- In the binomial expansion of $([g]-1)^m$ the term $[g^m]$ has coefficient one before like terms are collected. All other terms are scalar multiples of $[g^j]$ with $0\le j<m$.
- In a group $g^m=g^j$ with $j<m$ implies $g^{m-j}=1_G$.

## Expansion

Check the elementwise order convention in the source. Compare the coefficient of $[g^m]$ with zero before making any assumption on the characteristic. For the unit-additive case, apply augmentation to the sum of the two units $[g]$ and $-1$.

## Sources

- N. Epstein and J. Shapiro, *Rings where a non-nilpotent sum of units is a unit*, arXiv:2307.11036v6, for the group algebra criterion. The order bound follows by coefficient comparison.
