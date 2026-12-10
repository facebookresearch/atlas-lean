# Relation names of a full natural join

A base relation with name $R$ contributes the singleton $\{R\}$. A binary natural join contributes the union of the two sets of names if both operands contribute sets. Expressions with any other operator do not yield a set of names under this convention. In particular, this is a syntactic test for full natural joins, not a test for equivalence to a full join.

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), 1737–1767, §2, pp. 1741–1742 (the schema $\{R_1,\dots,R_m\}$ of a join query, and join plans as terms built from relation names and binary joins).
