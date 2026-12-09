# A group of order pq with p not dividing q − 1 is cyclic

Let $C_n$ denote a cyclic group of order $n$. Let $p < q$ be primes such that $p$ does not divide $q - 1$, and let $G$ be a group of order $pq$. Then $G$ is cyclic and is isomorphic both to $C_q \times C_p$ and to $C_{pq}$.

## Expansion

Statement prerequisites:

- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for cyclic groups
- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for $C_q \times C_p$
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the displayed isomorphisms

Proof prerequisites:

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_q \equiv 1 \pmod q$ and $n_p \equiv 1 \pmod p$
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid p$ and $n_p \mid q$, which force $n_q = n_p = 1$ when $p \nmid q - 1$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), so both Sylow subgroups are normal
- [A finite group whose Sylow subgroups are all normal is the direct product of them](../sylow-theorems/a-finite-group-with-normal-sylow-subgroups-is-their-direct-product.md), to write $G$ as the product of its Sylow subgroups
- [A group of prime order is cyclic](../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md), since those Sylow subgroups have prime orders $p$ and $q$
- [A direct product of two groups is cyclic exactly when the factors are cyclic and their orders, taken to be $0$ when infinite, are coprime](../../group-basics/cyclic-groups/product-of-groups-is-cyclic-iff-coprime-cyclic.md), since a product of cyclic groups of coprime orders is cyclic

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.14, p. 82, and p. 13 for the notation $C_n$.
