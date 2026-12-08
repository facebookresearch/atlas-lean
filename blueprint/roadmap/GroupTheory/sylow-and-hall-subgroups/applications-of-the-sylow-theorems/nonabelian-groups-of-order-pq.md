# Up to isomorphism there is exactly one nonabelian group of order pq when p divides q − 1

Let $C_n$ denote a cyclic group of order $n$. Let $p < q$ be primes with $p \mid q - 1$. All groups below are finite. Then there is a nonabelian group of order $pq$, and any two nonabelian groups of order $pq$ are isomorphic. Such a group is a semidirect product $C_q \rtimes_\theta C_p$ for a nontrivial homomorphism $\theta\colon C_p \to \operatorname{Aut}(C_q)$; with generators $a$ of $C_p$ and $b$ of $C_q$ it has the presentation

$$
\langle a, b \mid a^p = b^q = 1,\ aba^{-1} = b^{i} \rangle
$$

for any $i \in (\mathbb{Z}/q\mathbb{Z})^\times$ of multiplicative order $p$, where the exponent $i$ in $b^i$ is read via its least nonnegative representative in $\mathbb{Z}/q\mathbb{Z}$.

## Expansion

Statement prerequisites:

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism

- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for the semidirect product $C_q \rtimes_\theta C_p$
- [Abelian group](../../group-basics/abelian-group.md), for the nonabelian condition
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the cyclic factors
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md), for an element $i$ of multiplicative order $p$
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md), for the presentation

Proof prerequisites:

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $n_q \equiv 1 \pmod q$
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid p$, so the Sylow $q$-subgroup $Q$ is unique
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), so $Q$ is normal
- [A group with a normal subgroup and a complement is a semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), since a Sylow $p$-subgroup is a complement of $Q$
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for $\operatorname{Aut}(C_q) \cong (\mathbb{Z}/q\mathbb{Z})^\times$, of order $q - 1$
- [A finite subgroup of the units of an integral domain is cyclic](../../group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), since $(\mathbb{Z}/q\mathbb{Z})^\times$ is the unit group of the field $\mathbb{F}_q$, so it is cyclic
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for a subgroup of order $p$ of that cyclic group, since $p \mid q - 1$
- [Finite subgroups of a cyclic group are determined by their orders](../../group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md), for the uniqueness of that subgroup, so that all nontrivial $\theta$ have the same image
- [Semidirect products by a finite cyclic group with conjugate images are isomorphic](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-products-by-a-finite-cyclic-group-with-conjugate-images-are-isomorphic.md), to identify the semidirect products for different nontrivial $\theta$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.14, p. 82, using Summary 3.5, p. 45, and Lemma 3.19, p. 50; p. 13 for the notation $C_n$.
