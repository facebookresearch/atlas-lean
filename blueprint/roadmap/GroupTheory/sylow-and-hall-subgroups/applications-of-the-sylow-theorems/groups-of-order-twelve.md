# Classification of groups of order 12

Let $C_n$ denote a cyclic group of order $n$. Every group of order $12$ is isomorphic to exactly one of the following five groups: the cyclic group $C_{12}$; the abelian group $C_2 \times C_6$; the alternating group $A_4$; the product $S_3 \times C_2$; and the semidirect product $C_3 \rtimes C_4$ in which a generator of $C_4$ acts on $C_3$ by inversion, with presentation $\langle a, b \mid a^3 = b^4 = 1,\ bab^{-1} = a^{-1} \rangle$. Three of the five are nonabelian.

This node is still to be broken down into the steps of the classification.

## Depends on

- [Direct product of two groups](../../group-basics/products-and-standard-examples/direct-product-of-groups.md), for the direct products
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the classification up to isomorphism

- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md), for $A_4$
- [Semidirect product of groups](../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for $C_3 \rtimes C_4$
- [Symmetric group: the group of permutations of a set](../../automorphisms/automorphism-groups/symmetric-group.md), for $S_3$
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md), for the cyclic groups
- [Abelian group](../../group-basics/abelian-group.md), for the abelian and nonabelian groups
- [Group given by generators and relations](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md), for the presentation

## Proof depends on

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for the number of Sylow $3$-subgroups
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for the number of Sylow $3$-subgroups
- [A group with a normal subgroup and a complement is a semidirect product](../../extensions-and-cohomology/semidirect-products-and-split-extensions/a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md), for the case of a normal Sylow $3$-subgroup
- [Compatible isomorphisms of the factors give an isomorphism of semidirect products](../../extensions-and-cohomology/semidirect-products-and-split-extensions/compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md), to identify semidirect products whose actions differ by automorphisms of the factors

## Expansion

A good expansion has pages for:

1. if the Sylow $3$-subgroup $P$ of a group $G$ of order $12$ is not normal, then the action of $G$ on the four left cosets of $P$ is faithful and identifies $G$ with $A_4$ (Milne uses that the $8$ elements of order $3$ in $S_4$ lie in $A_4$);
2. if $P$ is normal, then $G = P \rtimes Q$ for a Sylow $2$-subgroup $Q \in \{C_4, C_2 \times C_2\}$, with one nonabelian group for each choice of $Q$, by listing the homomorphisms $Q \to \operatorname{Aut}(P) \cong C_2$ and applying [Compatible isomorphisms of the factors give an isomorphism of semidirect products](../../extensions-and-cohomology/semidirect-products-and-split-extensions/compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md);
3. the two abelian groups of order $12$, from the invariant-factor decomposition of finite abelian groups ([Invariant factor decomposition of finite abelian groups](../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md));
4. the five groups are pairwise nonisomorphic (element orders and centres distinguish them).

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.16, p. 83, the table of small groups, p. 15 (which names $C_{12}$ and $C_2 \times C_6$), and Example 3.11, p. 48 (the presentation, written there with $bab^{-1} = a^2$, equal to $a^{-1}$ since $a^3 = 1$); p. 13 for the notation $C_n$.
