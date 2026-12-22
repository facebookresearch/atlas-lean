# Size of a one-key bag join

Let $U$ and $V$ be finite sets of attributes with $U \cap V = \{a\}$, where equality of
attributes is decidable. Let $R$ and $S$ be finite
[bag relations](../../../databases/bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
on $U$ and $V$ with values in an arbitrary set $D$. For $i \in D$, let $f_i$ and $g_i$ be the
[key counts](key-counts.md) of $R$ and $S$: the numbers of rows with value $i$ at $a$,
counting multiplicities.

The natural join pairs rows that agree at $a$. Its [size](total-multiplicity.md), counting
multiplicities, is

$$
\lvert R \bowtie_a S \rvert = \sum_{i \in \operatorname{supp}(f)} f_i g_i.
$$

Only the finitely many keys with $f_i \ne 0$ enter the sum. If either bag is empty, both
sides are zero.
