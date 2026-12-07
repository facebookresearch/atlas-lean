# A group of order 2p is cyclic or dihedral

Let $p$ be an odd prime and $G$ a group of order $2p$. Then $G$ is cyclic, or $G$ is isomorphic to the dihedral group $D_p$ of order $2p$. These two cases exclude each other, since $D_p$ is not abelian for $p \ge 3$. For $p = 5$ this is the [exclusive classification of groups of order $10$](../../orders-and-spectra/groups-of-order-10/groups-of-order-10-classification-xor.md).

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism with $D_p$

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for cyclic groups
- [Dihedral group](../../group-basics/products-and-standard-examples/dihedral-group.md), for $D_p$
- [Abelian group](../../group-basics/abelian-group.md), for the distinction between the two cases

## Proof depends on

- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for elements $r$ and $s$ of orders $p$ and $2$
- [A subgroup of index two is normal](../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md), since $H = \langle r \rangle$ has index $2$ and is normal, so $srs^{-1} = r^i$ with $i^2 \equiv 1 \pmod p$, hence $i \equiv \pm 1$
- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for the case $i \equiv 1$: $G$ is abelian, so $G = \langle r \rangle \times \langle s \rangle$ internally
- [A direct product of two groups is cyclic exactly when the factors are cyclic and their orders, taken to be $0$ when infinite, are coprime](../../group-basics/cyclic-groups/product-of-groups-is-cyclic-iff-coprime-cyclic.md), since that product of cyclic groups of coprime orders $p$ and $2$ is cyclic
- [Dihedral groups from a cyclic subgroup of index two](../../orders-and-spectra/nonempty-mul-equiv-dihedral-group-of-ind.md), for the case $i \equiv -1$: every element $r^j s$ outside $H$ then has square $1$, so $G \cong D_p$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 4.15, p. 62; Example 1.36(b), p. 19, for $D_p$ nonabelian.
