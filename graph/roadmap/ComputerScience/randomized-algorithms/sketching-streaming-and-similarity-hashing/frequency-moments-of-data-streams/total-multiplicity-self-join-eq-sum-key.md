# Size of a bag self-join

Let $U$ be a finite subset of an attribute set with decidable equality, and let $a \in U$.
Let $R$ be a finite [bag relation](../../../databases/bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
on $U$ with values in an arbitrary set $D$. For $i \in D$, let $f_i$ count the rows of $R$
with value $i$ at $a$, including multiplicities.

Let $\pi$ be a permutation of the attribute set with $\pi(a) = a$ and $U \cap \pi(U) = \{a\}$.
In the copy $\pi(R)$ each attribute $b$ is renamed to $\pi(b)$, so the natural join matches
rows only on $a$. Its [size](total-multiplicity.md), counting multiplicities, is the second
frequency moment of the [key counts](key-counts.md):

$$
\lvert R \bowtie_a \pi(R) \rvert = F_2(f) = \sum_{i \in \operatorname{supp}(f)} f_i^2.
$$

The sum runs over the finitely many keys with $f_i \ne 0$ and is zero for the empty bag.
