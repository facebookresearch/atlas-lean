# The finite-field power residue kernel is the power subgroup

Let $k$ be a finite field of $q$ elements and let $m\ge1$ divide $q-1$. For $b\in k^\times$, one has $b^{(q-1)/m}=1$ if and only if $b$ is an $m$-th power in $k^\times$.

## Proof sketch

The unit group is cyclic of order $q-1$. Writing $b=g^j$ for a generator and $q-1=mt$, the displayed equality is equivalent to $mt\mid jt$, hence to $m\mid j$. That is exactly the power-subgroup condition.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)
- [Units of a finite group with zero have one fewer element](finite-group-with-zero-unit-cardinality.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Power residue symbol discussion before(A.16), printed p.86; the cyclic-group kernel computation is explicit.
